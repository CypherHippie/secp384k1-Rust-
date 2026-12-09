\\ Run with gp -fq verify.gp. A failed assertion exits with status 1.
\\
\\ PARI counts points on a j = 0 curve with the CM formula (ellcard and ellsea
\\ both return at once), so those calls repeat the argument the Go tools use
\\ in a second implementation. The check that doesn't lean on CM at all is
\\ hasse(): eight random points are killed by the prime n, and n is the only
\\ multiple of n in the Hasse interval, so the group order is n. isprime gives
\\ a proven answer (APR-CL or ECPP), not a probabilistic one.
check(v) = if(vecmin(v) != 1, print("Failed checks: ",v); quit(1));

\\ hasse(E, p, N, q) checks that the group order of E is N, where q is a prime
\\ dividing N with N/q small, using only Hasse's bound: random points have
\\ order divisible by q, and N is the only multiple of q in the interval.
hasse(E, p, N, q) =
{
  my(lo = p + 1 - 2*sqrtint(p) - 1, hi = p + 1 + 2*sqrtint(p) + 1, P, hit = 0);
  check([isprime(q), N%q==0, lo<=N, N<=hi, N-q<lo, N+q>hi]);
  for(i=1,8, P = random(E); check([ellmul(E,P,N)==[0]]);
    if(ellmul(E,P,N/q)!=[0], hit=1));
  check([hit]);
}

\\ koblitz(c, b, gx, n, h, hbits, beta, lam, A, B) checks one curve
\\ y^2 = x^3 + b over p = 2^384 - c: the primes, the group order, the twist
\\ order h * (hbits-bit prime), the generator, and the GLV constants.
koblitz(c, b, gx, n, h, hbits, beta, lam, A, B) =
{
  my(p = 2^384 - c, E, Et, t, r, G);
  E = ellinit([0,b],p);
  \\ With p = 3 mod 4, -1 is a non-residue, so y^2 = x^3 - b is the
  \\ quadratic twist.
  Et = ellinit([0,-b],p);
  t = ellcard(Et);
  r = lift(sqrt(Mod(gx^3+b,p)));
  G = [Mod(gx,p),Mod(min(r,p-r),p)];
  check([p%4==3,p%3==1,isprime(p),isprime(n)]);
  check([ellcard(E)==n,ellorder(E,G)==n]);
  hasse(E, p, n, n);
  check([t==2*(p+1)-n,t%h==0,isprime(t/h),logint(t/h,2)+1==hbits]);
  hasse(Et, p, t, t/h);
  check([Mod(beta,p)^3==1,beta!=1,Mod(lam,n)^3==1,lam!=1,ellmul(E,G,lam)==[beta*G[1],G[2]]]);
  check([(A[1]+lam*A[2])%n==0,(B[1]+lam*B[2])%n==0,A[1]*B[2]-A[2]*B[1]==n]);
  check(vector(2,i,abs(A[i])+abs(B[i])<2^193));
}

\\ Main curve: twist-optimal, b = 7.
{
  koblitz(225114369, 7, 1,
    0xfffffffffffffffffffffffffffffffffffffffffffffffe267ad6b9071c17330362ea374cbd1d5136432c91592e0c71,
    3, 383,
    0x7096eccefa2057c85292100cf31e330d82ba2e5a7fa3ed0d44a178f27282f01b4b1ac1a17616e57647a1cf30efa78cfc,
    0x1ed8c9e3ee45b84875020eea10bab47a8688231ff136628392fcfbfe630b58519d3a4d5bd879c1d4c5c7f45bb95b0608,
    [4426931732782146525873756167996138179436508151861783272776,-2756817100539413827891894226366311444892308428587373936637],
    [2756817100539413827891894226366311444892308428587373936637,7183748833321560353765650394362449624328816580449157209413]);
  print("main curve (c = 225114369, b = 7): ok");
}

\\ Embedding degree of the main curve: the order of p modulo n. PARI does not
\\ factor n - 1 on its own, so the factorization is given. GMP-ECM found the
\\ three large primes. The order equals n - 1 when p^((n-1)/q) != 1 for each
\\ prime q dividing n - 1.
{
  my(p = 2^384 - 225114369,
     n = 0xfffffffffffffffffffffffffffffffffffffffffffffffe267ad6b9071c17330362ea374cbd1d5136432c91592e0c71,
     qs = [2, 3, 167, 41659816547, 183754352803275497638628622673,
           642104387956438100322252792068265028447413169676402686388923165947313961]);
  check(vector(#qs,i,isprime(qs[i])));
  check([n-1 == 2^4*3*167*qs[4]*qs[5]*qs[6], Mod(p,n)^(n-1) == 1]);
  check(vector(#qs,i,Mod(p,n)^((n-1)/qs[i]) != 1));
  print("main curve embedding degree = n - 1: ok");
}

\\ Smallest c with b = 7.
{
  koblitz(464289, 7, 1,
    0xffffffffffffffffffffffffffffffffffffffffffffffffb9507b9c95e5c43bdca695014908513bac3f5f316d7b5103,
    9, 381,
    0x114bc6c1ab890315fab6e837fe1ec8a83f710d4d0a65dfb956f78f76e045481fc8fa88ce1d17ada6c968b2e31433f4e7,
    0x1b6be8e4d61f4a7aa9344b2feb94c649a703326b78a7d6a79548a9be408d99259c8ad2e47e3db7e2018eedfd8bb9ffc7,
    [4455985839122158548304480817625371162995140355045618113817,-2722779631016413538474346945007139991056261296121139086270],
    [2722779631016413538474346945007139991056261296121139086270,7178765470138572086778827762632511154051401651166757200087]);
  print("smallest-c curve (c = 464289, b = 7): ok");
}

\\ Twist-optimal with b = 11.
{
  koblitz(3474933, 11, 2,
    0xffffffffffffffffffffffffffffffffffffffffffffffff543c2d2ad7e2c5dbde01406eb73896c9be6b508b0374d0d1,
    3, 383,
    0xbdcba31d08f6fd7db454777840de584a90d4765c582466b089657045158a68836035253c00793b7b152627fd85955961,
    0x58ba1cbece1eab723d3c6ebc6f0bb834e2e06fea780246e15aebe82947ffacab6909a977292332e83b36362c23836897,
    [5519894953373286081329018189285906727620685037740158012313,-1308230982303028066324486688125457806456135551685336801888],
    [1308230982303028066324486688125457806456135551685336801888,6828125935676314147653504877411364534076820589425494814201]);
  print("twist-optimal curve (c = 3474933, b = 11): ok");
}

\\ Lean-certified curve. Only the orders are checked.
{
  my(p0 = 2^384 - 2^192 - 7036553, E0, Et0, t0,
     n0 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF1232A9EB53D369B8824641EC31FA9028AB47EA7B46F762DD);
  E0 = ellinit([0,7],p0);
  Et0 = ellinit([0,-7],p0);
  t0 = ellcard(Et0);
  check([isprime(p0),isprime(n0),ellcard(E0)==n0]);
  hasse(E0, p0, n0, n0);
  hasse(Et0, p0, t0, t0/160329);
  check([t0==2*(p0+1)-n0,t0%160329==0,isprime(t0/160329),logint(t0/160329,2)+1==367]);
  print("Lean-certified curve: ok");
}
quit;
