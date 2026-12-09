import K384.Count

/-! An elliptic curve primality criterion in the style of Goldwasser and
Kilian. A chain checked modulo N that kills a point by a prime q larger than
2√N + 1 proves that N is prime. Otherwise the least prime factor r of N is at
most √N, the chain gives a point of order q on the curve over 𝔽ᵣ, and that
curve has at most 2r + 1 points. The Hasse bound is not needed because q is
far larger than r. -/
namespace K384.Chain

theorem prime_of_chain {N q s k : ℕ} {b gx gy x y : ℤ} (hN : 1 < N) (hq : q.Prime)
    (h6 : Int.gcd (6 * b) N = 1) (hs : N < (s + 1) * (s + 1)) (hqs : 2 * s + 1 < q)
    (hg : (gy ^ 2 - (gx ^ 3 + b)) % (N : ℤ) = 0) (hk : k + 1 = q)
    (h : Reach N b gx gy k x y) (hx : (x - gx) % (N : ℤ) = 0)
    (hy : (y + gy) % (N : ℤ) = 0) : N.Prime := by
  by_contra hnp
  have hr : (N.minFac).Prime := Nat.minFac_prime (by omega)
  have hdvd : N.minFac ∣ N := Nat.minFac_dvd N
  have hsq : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  generalize N.minFac = r at hr hdvd hsq
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hrs : r ≤ s := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hrz : (r : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
  have h6' : ((6 * b : ℤ) : ZMod r) ≠ 0 := by
    intro hc
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp hc
    have h2 := Int.dvd_coe_gcd h1 hrz
    rw [h6] at h2
    have h3 : r ∣ 1 := by exact_mod_cast h2
    exact hr.one_lt.ne' (Nat.dvd_one.mp h3)
  have hmul := h.closes h6' hrz hg hx hy
  rw [hk] at hmul
  have hord := addOrderOf_eq_prime hmul (gen_ne_zero h6' hrz hg)
  haveI := finite_point (r := r) (b := b) h6'
  have hle := Nat.le_of_dvd Nat.card_pos (hord ▸ addOrderOf_dvd_natCard (gen h6' hrz hg))
  have := card_point_le (r := r) (b := b) h6'
  omega

end K384.Chain
