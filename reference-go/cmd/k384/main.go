// Command k384 searches for, derives and verifies parameters of 384-bit
// analogues of secp256k1.
//
//	k384 search -k 384 -m 0 -from 1 -to 1000000
//	k384 params -k 384 -m 0 -c 464289 -b 7
//	k384 verify
//	k384 lean -c 464289 -b 7 -name Preferred
//	k384 limbs > lean/K384/Limbs/Gen.lean
package main

import (
	"flag"
	"fmt"
	"math/big"
	"os"
	"runtime"
	"sort"
	"sync"

	k384 "github.com/roasbeef/secp384k1/curvesearch"
	"github.com/roasbeef/secp384k1/limbmodel"
)

var one = big.NewInt(1)

// prime builds p = 2^k - 2^m - c, where m = 0 drops the middle term.
func prime(k, m uint, c int64) *big.Int {
	p := new(big.Int).Lsh(one, k)
	if m > 0 {
		p.Sub(p, new(big.Int).Lsh(one, m))
	}

	return p.Sub(p, big.NewInt(c))
}

// hit is one prime-order curve found by the search.
type hit struct {
	c         int64
	pMod4     int64
	nBelowP   bool
	nBits     int
	bMin      int64
	isB7      bool
	twistH    *big.Int
	twistBits int
	twistOK   bool
	embedOK   bool
	n         *big.Int
}

// scan examines one value of c and returns every prime-order sextic twist.
func scan(k, m uint, c int64, maxB int64) []hit {
	p := prime(k, m, c)
	if new(big.Int).Mod(p, big.NewInt(3)).Int64() != 1 {
		return nil
	}
	if !p.ProbablyPrime(0) {
		return nil
	}

	orders, err := k384.SixOrders(p)
	if err != nil {
		return nil
	}

	var hits []hit
	for _, n := range orders {
		if !n.ProbablyPrime(8) {
			continue
		}

		h := hit{
			c:       c,
			pMod4:   new(big.Int).Mod(p, big.NewInt(4)).Int64(),
			nBelowP: n.Cmp(p) < 0,
			nBits:   n.BitLen(),
			n:       n,
		}

		// Find the smallest positive b whose curve has this order.
		for b := int64(1); b <= maxB; b++ {
			cv := &k384.Curve{P: p, B: big.NewInt(b)}
			got := cv.Order(orders)
			if got != nil && got.Cmp(n) == 0 {
				if h.bMin == 0 {
					h.bMin = b
				}
				if b == 7 {
					h.isB7 = true
				}
			}
			if h.bMin != 0 && b >= 7 {
				break
			}
		}

		// The quadratic twist has order 2(p+1) - n.
		tw := new(big.Int).Add(p, one)
		tw.Lsh(tw, 1).Sub(tw, n)
		sm, rem := k384.SmoothPart(tw, 1<<16)
		h.twistH = sm
		h.twistBits = rem.BitLen()
		h.twistOK = rem.ProbablyPrime(8)
		h.embedOK = k384.EmbeddingDegreeAbove(p, n, 2000)

		hits = append(hits, h)
	}

	return hits
}

func search(args []string) {
	fs := flag.NewFlagSet("search", flag.ExitOnError)
	k := fs.Uint("k", 384, "field size in bits")
	m := fs.Uint("m", 0, "middle term exponent, 0 for p = 2^k - c")
	from := fs.Int64("from", 1, "first c")
	to := fs.Int64("to", 1000000, "last c")
	maxB := fs.Int64("maxb", 200, "largest b to try")
	workers := fs.Int("workers", runtime.NumCPU(), "goroutines")
	mod4 := fs.Int64("pmod4", 0, "keep only p with this residue mod 4")
	fs.Parse(args)

	// 2^k and 2^m are both 0 mod 4, so p mod 4 depends on c alone.
	if *k < 2 || (*m > 0 && *m < 2) {
		fmt.Fprintln(os.Stderr, "k and m must be at least 2")
		os.Exit(2)
	}
	skip := func(c int64) bool {
		return c%2 == 0 || (*mod4 != 0 && (4-c%4)%4 != *mod4)
	}

	const chunk = 1 << 14

	var (
		mu   sync.Mutex
		wg   sync.WaitGroup
		all  []hit
		next = make(chan int64, *workers)
	)
	for w := 0; w < *workers; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for start := range next {
				var local []hit
				end := min(start+chunk-1, *to)
				for c := start; c <= end; c++ {
					// p must be odd.
					if skip(c) {
						continue
					}
					local = append(
						local, scan(*k, *m, c, *maxB)...,
					)
				}
				mu.Lock()
				all = append(all, local...)
				mu.Unlock()
			}
		}()
	}
	for start := *from; start <= *to; start += chunk {
		next <- start
	}
	close(next)
	wg.Wait()

	sort.Slice(all, func(i, j int) bool {
		if all[i].c != all[j].c {
			return all[i].c < all[j].c
		}
		return all[i].n.Cmp(all[j].n) < 0
	})

	fmt.Println("c\tp%4\tn<p\tnbits\tbmin\tb7\ttwist_h\ttwist_rem_bits" +
		"\ttwist_rem_prime\tembed>2000")
	for _, h := range all {
		fmt.Printf("%d\t%d\t%v\t%d\t%d\t%v\t%s\t%d\t%v\t%v\n",
			h.c, h.pMod4, h.nBelowP, h.nBits, h.bMin, h.isB7,
			h.twistH, h.twistBits, h.twistOK, h.embedOK)
	}
}

// derive computes and checks every parameter of one curve. It returns an
// error when a claim fails.
func derive(k, m uint, c, b int64, verbose bool) (*big.Int, *k384.GLV, error) {
	p := prime(k, m, c)
	if !p.ProbablyPrime(64) {
		return nil, nil, fmt.Errorf("p is not prime")
	}
	orders, err := k384.SixOrders(p)
	if err != nil {
		return nil, nil, err
	}

	cv := &k384.Curve{P: p, B: big.NewInt(b)}
	n := cv.Order(orders)
	if n == nil {
		return nil, nil, fmt.Errorf("could not identify the group order")
	}
	if !n.ProbablyPrime(64) {
		return nil, nil, fmt.Errorf("group order %x is not prime", n)
	}

	g := cv.Generator()
	gx, gy := cv.Affine(g)
	if !cv.Mul(n, g).IsInfinity() {
		return nil, nil, fmt.Errorf("n*G is not the identity")
	}

	glv, err := cv.DeriveGLV(n, g)
	if err != nil {
		return nil, nil, err
	}
	bits, err := glv.Check(cv, n, g)
	if err != nil {
		return nil, nil, err
	}

	tw := new(big.Int).Add(p, one)
	tw.Lsh(tw, 1).Sub(tw, n)
	sm, rem := k384.SmoothPart(tw, 1<<20)

	if verbose {
		fmt.Printf("p       = 0x%x\n", p)
		fmt.Printf("p mod 4 = %d, p mod 3 = %d\n",
			new(big.Int).Mod(p, big.NewInt(4)),
			new(big.Int).Mod(p, big.NewInt(3)))
		fmt.Printf("b       = %d\n", b)
		fmt.Printf("n       = 0x%x (%d bits, n<p: %v)\n", n,
			n.BitLen(), n.Cmp(p) < 0)
		fmt.Printf("2^k - n = %d bits\n",
			new(big.Int).Sub(new(big.Int).Lsh(one, k), n).BitLen())
		fmt.Printf("Gx      = 0x%x\n", gx)
		fmt.Printf("Gy      = 0x%x\n", gy)
		fmt.Printf("twist   = %s * (%d-bit remainder, prime: %v)\n",
			sm, rem.BitLen(), rem.ProbablyPrime(64))
		fmt.Printf("embedding degree > 100000: %v\n",
			k384.EmbeddingDegreeAbove(p, n, 100000))
		fmt.Printf("beta    = 0x%x\n", glv.Beta)
		fmt.Printf("lambda  = 0x%x\n", glv.Lambda)
		fmt.Printf("A       = (%s, %s)\n", glv.A[0], glv.A[1])
		fmt.Printf("B       = (%s, %s)\n", glv.B[0], glv.B[1])
		fmt.Printf("split halves are below 2^%d in magnitude\n", bits)

		// The curve over F_n with p points, which forms a 2-cycle with
		// this one in the way secq256k1 does with secp256k1.
		if dual, err := k384.SixOrders(n); err == nil {
			for bb := int64(1); bb < 1000; bb++ {
				dc := &k384.Curve{P: n, B: big.NewInt(bb)}
				if o := dc.Order(dual); o != nil && o.Cmp(p) == 0 {
					fmt.Printf("cycle partner: y^2 = x^3 + %d "+
						"over F_n has p points\n", bb)
					break
				}
			}
		}
	}

	return n, glv, nil
}

func params(args []string) {
	fs := flag.NewFlagSet("params", flag.ExitOnError)
	k := fs.Uint("k", 384, "field size in bits")
	m := fs.Uint("m", 0, "middle term exponent, 0 for p = 2^k - c")
	c := fs.Int64("c", 464289, "low constant")
	b := fs.Int64("b", 7, "curve constant")
	fs.Parse(args)

	if _, _, err := derive(*k, *m, *c, *b, true); err != nil {
		fmt.Fprintln(os.Stderr, "FAIL:", err)
		os.Exit(1)
	}
}

func hex(s string) *big.Int {
	v, ok := new(big.Int).SetString(s, 16)
	if !ok {
		panic(s)
	}

	return v
}

func dec(s string) *big.Int {
	v, ok := new(big.Int).SetString(s, 10)
	if !ok {
		panic(s)
	}

	return v
}

// verify re-derives the constants published on the btcd docs/k384-curves
// branch and compares them with the published values. It does not use a point
// counting algorithm. The group order is pinned down by the six orders the CM
// theory allows together with a point of prime order n.
func verify() {
	fail := false
	check := func(name string, ok bool) {
		status := "ok"
		if !ok {
			status = "FAIL"
			fail = true
		}
		fmt.Printf("%-58s %s\n", name, status)
	}

	// The preferred candidate, p = 2^384 - 464289.
	n1 := hex("ffffffffffffffffffffffffffffffffffffffffffffffffb9507b9c" +
		"95e5c43bdca695014908513bac3f5f316d7b5103")
	beta := hex("114bc6c1ab890315fab6e837fe1ec8a83f710d4d0a65dfb956f78f76" +
		"e045481fc8fa88ce1d17ada6c968b2e31433f4e7")
	lam := hex("1b6be8e4d61f4a7aa9344b2feb94c649a703326b78a7d6a79548a9be" +
		"408d99259c8ad2e47e3db7e2018eedfd8bb9ffc7")
	pubA := [2]*big.Int{
		dec("4455985839122158548304480817625371162995140355045618113817"),
		dec("-2722779631016413538474346945007139991056261296121139086270"),
	}
	pubB := [2]*big.Int{
		dec("2722779631016413538474346945007139991056261296121139086270"),
		dec("7178765470138572086778827762632511154051401651166757200087"),
	}

	n, glv, err := derive(384, 0, 464289, 7, false)
	check("preferred: p, n prime, n*G = 0, GLV identities", err == nil)
	if err == nil {
		p := prime(384, 0, 464289)
		cv := &k384.Curve{P: p, B: big.NewInt(7)}
		g := cv.Generator()
		gx, _ := cv.Affine(g)
		check("preferred: G has x = 1", gx.Cmp(one) == 0)
		check("preferred: n matches the published value", n.Cmp(n1) == 0)
		check("preferred: n < p", n.Cmp(p) < 0)

		pub := &k384.GLV{Beta: beta, Lambda: lam, A: pubA, B: pubB}
		bits, err := pub.Check(cv, n, g)
		check("preferred: published beta, lambda, A, B are valid",
			err == nil)
		check("preferred: published split bound is 2^192", bits == 192)
		check("preferred: derived lambda matches the published value",
			glv.Lambda.Cmp(lam) == 0 && glv.Beta.Cmp(beta) == 0)

		tw := new(big.Int).Add(p, one)
		tw.Lsh(tw, 1).Sub(tw, n)
		q, r := new(big.Int).QuoRem(tw, big.NewInt(9), new(big.Int))
		check("preferred: twist order is 9 * (381-bit prime)",
			r.Sign() == 0 && q.BitLen() == 381 && q.ProbablyPrime(64))
		check("preferred: embedding degree > 100000",
			k384.EmbeddingDegreeAbove(p, n, 100000))
	}

	// The original Lean candidate, p = 2^384 - 2^192 - 7036553.
	n0 := hex("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF1232A9EB" +
		"53D369B8824641EC31FA9028AB47EA7B46F762DD")
	gy0 := hex("5054EC3878C6B077F6812FE062C7497DA471E352F1C0956B68CCC1A9" +
		"84B9386092D2367B42DD3C5EF8317349DD94DDF5")
	n, _, err = derive(384, 192, 7036553, 7, false)
	check("original: p, n prime, n*G = 0, GLV identities", err == nil)
	if err == nil {
		p := prime(384, 192, 7036553)
		cv := &k384.Curve{P: p, B: big.NewInt(7)}
		gx, gy := cv.Affine(cv.Generator())
		check("original: n matches the published value", n.Cmp(n0) == 0)
		check("original: G = (1, published Gy)",
			gx.Cmp(one) == 0 && gy.Cmp(gy0) == 0)
		check("original: p < n < 2^384",
			p.Cmp(n) < 0 && n.BitLen() == 384)

		tw := new(big.Int).Add(p, one)
		tw.Lsh(tw, 1).Sub(tw, n)
		q, r := new(big.Int).QuoRem(tw, big.NewInt(160329),
			new(big.Int))
		check("original: twist order is 160329 * (367-bit prime)",
			r.Sign() == 0 && q.BitLen() == 367 && q.ProbablyPrime(64))
	}

	// The two twist-optimal candidates found by the wider search. The
	// remaining constants of the b = 7 curve are pinned by the tests of the
	// root package, which implements it.
	for _, tc := range []struct {
		name string
		c, b int64
		n    string
	}{
		{
			"twist-optimal b=7", 225114369, 7,
			"fffffffffffffffffffffffffffffffffffffffffffffffe267ad6b9" +
				"071c17330362ea374cbd1d5136432c91592e0c71",
		},
		{
			"twist-optimal b=11", 3474933, 11,
			"ffffffffffffffffffffffffffffffffffffffffffffffff543c2d2a" +
				"d7e2c5dbde01406eb73896c9be6b508b0374d0d1",
		},
	} {
		n, _, err := derive(384, 0, tc.c, tc.b, false)
		check(tc.name+": p, n prime, n*G = 0, GLV identities", err == nil)
		if err != nil {
			continue
		}
		check(tc.name+": n matches the published value",
			n.Cmp(hex(tc.n)) == 0)

		p := prime(384, 0, tc.c)
		check(tc.name+": n < p and n has 384 bits",
			n.Cmp(p) < 0 && n.BitLen() == 384)
		check(tc.name+": p = 3 mod 4", p.Bit(0) == 1 && p.Bit(1) == 1)

		tw := new(big.Int).Add(p, one)
		tw.Lsh(tw, 1).Sub(tw, n)
		q, r := new(big.Int).QuoRem(tw, big.NewInt(3), new(big.Int))
		check(tc.name+": twist order is 3 * (383-bit prime)",
			r.Sign() == 0 && q.BitLen() == 383 && q.ProbablyPrime(64))
		check(tc.name+": embedding degree > 100000",
			k384.EmbeddingDegreeAbove(p, n, 100000))
	}

	// The exact embedding degree of the main curve. The factorization of
	// n - 1 came from GMP-ECM, and it shows that p is a primitive root
	// modulo n.
	var nm1 []*big.Int
	for _, q := range []string{
		"2", "3", "167", "41659816547",
		"183754352803275497638628622673",
		"642104387956438100322252792068265028447413169676402686388923" +
			"165947313961",
	} {
		v, _ := new(big.Int).SetString(q, 10)
		nm1 = append(nm1, v)
	}
	check("twist-optimal b=7: embedding degree is n - 1",
		k384.IsPrimitiveRoot(
			prime(384, 0, 225114369),
			hex("fffffffffffffffffffffffffffffffffffffffffffffffe267ad6b9"+
				"071c17330362ea374cbd1d5136432c91592e0c71"),
			nm1,
		))

	if fail {
		os.Exit(1)
	}
}

// limbs prints the Lean model of the limb arithmetic in the root package. It
// reads field.go and scalar.go from the current directory.
func limbs() {
	fs, err := limbmodel.ExtractAll(".")
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	fmt.Print(limbmodel.LeanFile(fs))
}

func main() {
	if len(os.Args) < 2 {
		fmt.Fprintln(os.Stderr, "usage: k384 search|params|verify|lean|limbs")
		os.Exit(2)
	}

	switch os.Args[1] {
	case "search":
		search(os.Args[2:])
	case "params":
		params(os.Args[2:])
	case "verify":
		verify()
	case "lean":
		lean(os.Args[2:])
	case "limbs":
		limbs()
	default:
		fmt.Fprintln(os.Stderr, "usage: k384 search|params|verify|lean|limbs")
		os.Exit(2)
	}
}
