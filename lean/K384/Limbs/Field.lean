import K384.Limbs.Sqr

/-! The field operations of `field.go`: the reduction modulo p and the
operations built on it. Every operation returns six machine words that stand
for the right residue modulo p, in the weakly reduced form `Rep`, and
`Normalize` returns the canonical representative. -/
namespace K384.Limbs
open K384.Limbs.Tactic


/-- Folding a carry: `c * 2^384` is added to `r` modulo p by adding
`c * 225114369` to the low limb. When that addition carries out of the top
limb, the constant is added once more. That second addition is a plain wrapping
add of the low limb, and it cannot wrap because `(c + 1) * 225114369` is at
most 2^64. The weaker bound `c * 225114369 < 2^64` would not be enough. -/
theorem fold_rel {c r0 r1 r2 r3 r4 r5 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : ℕ}
    (hx1 : x1 = wmul c 225114369) (hx2 : x2 = addLo r0 x1 0) (hx3 : x3 = addCy r0 x1 0) (hx4 : x4 = addLo r1 0 x3) (hx5 : x5 = addCy r1 0 x3) (hx6 : x6 = addLo r2 0 x5) (hx7 : x7 = addCy r2 0 x5) (hx8 : x8 = addLo r3 0 x7) (hx9 : x9 = addCy r3 0 x7) (hx10 : x10 = addLo r4 0 x9) (hx11 : x11 = addCy r4 0 x9) (hx12 : x12 = addLo r5 0 x11) (hx13 : x13 = addCy r5 0 x11) (hx14 : x14 = wmul x13 225114369) (hx15 : x15 = wadd x2 x14)
    (hr : lt6 (r0, r1, r2, r3, r4, r5)) (hc : (c + 1) * 225114369 ≤ W) :
    Rep (x15, x4, x6, x8, x10, x12) (val6 (r0, r1, r2, r3, r4, r5) + W6 * c) := by
  simp only [Rep, lt6, val6] at *
  simp only [wmul, addLo, addCy, wadd] at *
  have h13 : x13 = 0 ∨ x13 = 1 := by omega
  refine ⟨?_, c + x13, ?_⟩ <;> rcases h13 with h | h <;> omega

theorem foldCarry_spec (r0 r1 r2 r3 r4 r5 c : ℕ)
    (hr : lt6 (r0, r1, r2, r3, r4, r5)) (hc : (c + 1) * 225114369 ≤ W) :
    Rep (Gen.foldCarry r0 r1 r2 r3 r4 r5 c) (val6 (r0, r1, r2, r3, r4, r5) + W6 * c) := by
  unfold Gen.foldCarry
  lift_lets
  let_intros
  have_hx h := fold_rel 1 15 hr hc
  exact h


/-- The first fold of the reduction: the low half plus `225114369` times the
high half, as six words and an overflow `x36` that is small enough to fold. -/
theorem reduce_rel {t6 t7 t8 t9 t10 t11 t0 t1 t2 t3 t4 t5 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 : ℕ}
    (hx1 : x1 = mulHi t6 225114369) (hx2 : x2 = mulLo t6 225114369) (hx3 : x3 = mulHi t7 225114369) (hx4 : x4 = mulLo t7 225114369) (hx5 : x5 = mulHi t8 225114369) (hx6 : x6 = mulLo t8 225114369) (hx7 : x7 = mulHi t9 225114369) (hx8 : x8 = mulLo t9 225114369) (hx9 : x9 = mulHi t10 225114369) (hx10 : x10 = mulLo t10 225114369) (hx11 : x11 = mulHi t11 225114369) (hx12 : x12 = mulLo t11 225114369) (hx13 : x13 = addLo t0 x2 0) (hx14 : x14 = addCy t0 x2 0) (hx15 : x15 = addLo t1 x4 x14) (hx16 : x16 = addCy t1 x4 x14) (hx17 : x17 = addLo t2 x6 x16) (hx18 : x18 = addCy t2 x6 x16) (hx19 : x19 = addLo t3 x8 x18) (hx20 : x20 = addCy t3 x8 x18) (hx21 : x21 = addLo t4 x10 x20) (hx22 : x22 = addCy t4 x10 x20) (hx23 : x23 = addLo t5 x12 x22) (hx24 : x24 = addCy t5 x12 x22) (hx25 : x25 = addLo x15 x1 0) (hx26 : x26 = addCy x15 x1 0) (hx27 : x27 = addLo x17 x3 x26) (hx28 : x28 = addCy x17 x3 x26) (hx29 : x29 = addLo x19 x5 x28) (hx30 : x30 = addCy x19 x5 x28) (hx31 : x31 = addLo x21 x7 x30) (hx32 : x32 = addCy x21 x7 x30) (hx33 : x33 = addLo x23 x9 x32) (hx34 : x34 = addCy x23 x9 x32) (hx35 : x35 = wadd x11 x34) (hx36 : x36 = wadd x24 x35)
    (ht : lt12 (t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11)) :
    lt6 (x13, x25, x27, x29, x31, x33) ∧ (x36 + 1) * 225114369 ≤ W ∧
      val6 (x13, x25, x27, x29, x31, x33) + W6 * x36 + P * val6 (t6, t7, t8, t9, t10, t11) =
        val12 (t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11) := by
  simp only [lt12, val12, lt6, val6] at *
  limb_facts
  simp only [wadd] at *
  have c11 : x11 ≤ 225114368 := by clear * - ex12 ht; omega
  have e35 : x35 = x11 + x34 := by clear * - hx35 c11 bx34; omega
  have e36 : x36 = x24 + x11 + x34 := by
    clear * - hx36 e35 c11 bx34 bx24; omega
  refine ⟨⟨bx13, bx25, bx27, bx29, bx31, bx33⟩,
    by clear * - e36 c11 bx34 bx24; omega, ?_⟩
  subst e36
  clear hx35 hx36 e35 c11 ht bx1 bx2 bx3 bx4 bx5 bx6 bx7 bx8 bx9 bx10 bx11 bx12
    bx13 bx14 bx15 bx16 bx17 bx18 bx19 bx20 bx21 bx22 bx23 bx24 bx25 bx26 bx27
    bx28 bx29 bx30 bx31 bx32 bx33 bx34
  omega

/-- `reduce` returns a weakly reduced representative of a 768-bit value. -/
theorem reduce_spec (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 v : ℕ) (ht : Is12 (t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11) v) :
    Rep (Gen.reduce t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11) v := by
  obtain ⟨ht, rfl⟩ := ht
  unfold Gen.reduce
  lift_lets
  let_intros
  have_hx r := reduce_rel 1 36 ht
  subst hx37
  obtain ⟨hl, k, hk⟩ := foldCarry_spec _ _ _ _ _ _ _ r.1 r.2.1
  refine ⟨hl, k + val6 (t6, t7, t8, t9, t10, t11), ?_⟩
  have e := r.2.2
  clear_hx
  clear r hl ht
  simp only [val6] at hk e ⊢
  omega

/-- `Mul` returns a representative of the product. -/
theorem fieldMul_spec (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ) (ha : lt6 (a0, a1, a2, a3, a4, a5)) (hb : lt6 (b0, b1, b2, b3, b4, b5)) :
    Rep (Gen.fieldMul a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5) (val6 (a0, a1, a2, a3, a4, a5) * val6 (b0, b1, b2, b3, b4, b5)) := by
  unfold Gen.fieldMul
  lift_lets
  let_intros
  subst hx1
  subst hx2
  exact reduce_spec _ _ _ _ _ _ _ _ _ _ _ _ _ (mul6_spec _ _ _ _ _ _ _ _ _ _ _ _ ha hb)

/-- `Square` returns a representative of the square. It is the squaring code
followed by the reduction and the fold, written out in one function. -/
theorem fieldSqr_spec (a0 a1 a2 a3 a4 a5 : ℕ) (ha : lt6 (a0, a1, a2, a3, a4, a5)) :
    Rep (Gen.fieldSqr a0 a1 a2 a3 a4 a5) (val6 (a0, a1, a2, a3, a4, a5) * val6 (a0, a1, a2, a3, a4, a5)) := by
  unfold Gen.fieldSqr
  lift_lets
  let_intros
  have_hx s := sqr_rel 1 140 ha
  have_hx r := reduce_rel 141 36 s.1
  have_hx f := fold_rel 177 15 r.1 r.2.1
  obtain ⟨hl, k, hk⟩ := f
  refine ⟨hl, k + val6 (x130, x132, x134, x136, x138, x140), ?_⟩
  have e := r.2.2
  have es := s.2
  clear_hx
  clear r s hl ha
  omega


/-- `Add` returns a representative of the sum. -/
theorem fieldAdd_spec (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ) (ha : lt6 (a0, a1, a2, a3, a4, a5)) (hb : lt6 (b0, b1, b2, b3, b4, b5)) :
    Rep (Gen.fieldAdd a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5) (val6 (a0, a1, a2, a3, a4, a5) + val6 (b0, b1, b2, b3, b4, b5)) := by
  unfold Gen.fieldAdd
  lift_lets
  let_intros
  have h1 : lt6 (x1, x3, x5, x7, x9, x11) ∧ (x12 + 1) * 225114369 ≤ W ∧
      val6 (x1, x3, x5, x7, x9, x11) + W6 * x12 = val6 (a0, a1, a2, a3, a4, a5) + val6 (b0, b1, b2, b3, b4, b5) := by
    simp only [lt6, val6, addLo, addCy] at *
    omega
  have_hx f := fold_rel 13 15 h1.1 h1.2.1
  obtain ⟨hl, k, hk⟩ := f
  exact ⟨hl, k, hk.trans h1.2.2⟩


/-- `Sub` returns a representative of the difference: its result plus `b` is
congruent to `a`. A borrow out of the top limb means the limbs hold
`a - b + 2^384`, and the code then subtracts `225114369` from the low limb. -/
theorem fieldSub_spec (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ) (ha : lt6 (a0, a1, a2, a3, a4, a5)) (hb : lt6 (b0, b1, b2, b3, b4, b5)) :
    lt6 (Gen.fieldSub a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5) ∧
      ∃ k, val6 (Gen.fieldSub a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5) + val6 (b0, b1, b2, b3, b4, b5) = val6 (a0, a1, a2, a3, a4, a5) + P * k := by
  unfold Gen.fieldSub
  lift_lets
  let_intros
  simp only [lt6, val6] at ha hb ⊢
  have t0 := sub_step hx1 hx2 ha.1 hb.1 (by omega)
  have t1 := sub_step hx3 hx4 ha.2.1 hb.2.1 (by omega)
  have t2 := sub_step hx5 hx6 ha.2.2.1 hb.2.2.1 (by omega)
  have t3 := sub_step hx7 hx8 ha.2.2.2.1 hb.2.2.2.1 (by omega)
  have t4 := sub_step hx9 hx10 ha.2.2.2.2.1 hb.2.2.2.2.1 (by omega)
  have t5 := sub_step hx11 hx12 ha.2.2.2.2.2 hb.2.2.2.2.2 (by omega)
  simp only [wmul] at hx13 hx26
  have u0 := sub_step hx14 hx15 (by omega) (by omega) (by omega)
  have u1 := sub_step hx16 hx17 (by omega) (by omega) (by omega)
  have u2 := sub_step hx18 hx19 (by omega) (by omega) (by omega)
  have u3 := sub_step hx20 hx21 (by omega) (by omega) (by omega)
  have u4 := sub_step hx22 hx23 (by omega) (by omega) (by omega)
  have u5 := sub_step hx24 hx25 (by omega) (by omega) (by omega)
  simp only [wsub] at hx27
  have h12 : x12 = 0 ∨ x12 = 1 := by omega
  have h25 : x25 = 0 ∨ x25 = 1 := by omega
  clear hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 hx11 hx12 hx14 hx15 hx16 hx17 hx18 hx19 hx20
    hx21 hx22 hx23 hx24 hx25
  refine ⟨?_, x12 + x25, ?_⟩ <;> rcases h12 with h | h <;> rcases h25 with h' | h' <;> omega

/-- `Negate` returns a representative of the negation: its result plus `a` is
a multiple of p. -/
theorem fieldNeg_spec (a0 a1 a2 a3 a4 a5 : ℕ) (ha : lt6 (a0, a1, a2, a3, a4, a5)) :
    lt6 (Gen.fieldNeg a0 a1 a2 a3 a4 a5) ∧
      ∃ k, val6 (Gen.fieldNeg a0 a1 a2 a3 a4 a5) + val6 (a0, a1, a2, a3, a4, a5) = P * k := by
  unfold Gen.fieldNeg
  lift_lets
  let_intros
  subst hx1
  have h := fieldSub_spec 0 0 0 0 0 0 a0 a1 a2 a3 a4 a5 (by simp [lt6]) ha
  obtain ⟨hl, k, hk⟩ := h
  refine ⟨hl, k, ?_⟩
  simp only [val6] at hk ⊢
  omega


/-- One `mulAdd(a, k, 0, c)` step of `MulInt`: the word `r` and the carry `c'`
hold `a * k + c`, and a carry below `k` stays below `k`. -/
theorem mulInt_step {a k c hi lo s cy t r cy2 c' : ℕ}
    (h1 : hi = mulHi a k) (h2 : lo = mulLo a k) (h3 : s = addLo lo 0 0)
    (h4 : cy = addCy lo 0 0) (h5 : t = wadd hi cy) (h6 : r = addLo s c 0)
    (h7 : cy2 = addCy s c 0) (h8 : c' = wadd t cy2)
    (ha : a < W) (hc : c ≤ k - 1) (hk : k < W) :
    r < W ∧ c' ≤ k - 1 ∧ r + W * c' = a * k + c := by
  have e1 := mul_pair h1 h2
  have b2 := mulLo_lt' h2
  have e3 := add_pair h3 h4
  have b3 := addLo_lt' h3
  have e6 := add_pair h6 h7
  have b6 := addLo_lt' h6
  have p : a * k ≤ 18446744073709551615 * k := Nat.mul_le_mul_right k (by omega)
  simp only [wadd] at h5 h8
  clear h1 h2 h3 h4 h6 h7
  generalize a * k = q at *
  have z : cy = 0 := by omega
  subst z
  have bh : hi ≤ k - 1 := by omega
  have e : c' = hi + cy2 := by omega
  refine ⟨b6, ?_, ?_⟩ <;> omega

/-- `MulInt` returns a representative of `a * k`, for a multiplier small enough
that its overflow can be folded: `k * 225114369` at most 2^64, which every
`k` below 2^36 meets. -/
theorem fieldMulInt_spec (a0 a1 a2 a3 a4 a5 k : ℕ) (ha : lt6 (a0, a1, a2, a3, a4, a5))
    (hk : k * 225114369 ≤ W) :
    Rep (Gen.fieldMulInt a0 a1 a2 a3 a4 a5 k) (val6 (a0, a1, a2, a3, a4, a5) * k) := by
  unfold Gen.fieldMulInt
  lift_lets
  let_intros
  have key : val6 (a0, a1, a2, a3, a4, a5) * k = (a0 * k) + W * (a1 * k) + W2 * (a2 * k) + W3 * (a3 * k) + W4 * (a4 * k) + W5 * (a5 * k) := by
    simp only [val6]
    ring
  simp only [lt6] at ha
  have hkW : k < W := by omega
  have e0 := mul_pair hx1 hx2
  have b0 := mulLo_lt' hx2
  have c0 : x1 ≤ k - 1 := by
    have p : a0 * k ≤ 18446744073709551615 * k := Nat.mul_le_mul_right k (by omega)
    clear * - e0 p hkW
    generalize a0 * k = q at *
    omega
  obtain ⟨b1, c1, e1⟩ := mulInt_step hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx10 ha.2.1 c0 hkW
  obtain ⟨b2, c2, e2⟩ := mulInt_step hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx18 ha.2.2.1 c1 hkW
  obtain ⟨b3, c3, e3⟩ := mulInt_step hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 ha.2.2.2.1 c2 hkW
  obtain ⟨b4, c4, e4⟩ := mulInt_step hx27 hx28 hx29 hx30 hx31 hx32 hx33 hx34 ha.2.2.2.2.1 c3 hkW
  obtain ⟨b5, c5, e5⟩ := mulInt_step hx35 hx36 hx37 hx38 hx39 hx40 hx41 hx42 ha.2.2.2.2.2 c4 hkW
  have h1 : lt6 (x2, x8, x16, x24, x32, x40) ∧ (x42 + 1) * 225114369 ≤ W ∧
      val6 (x2, x8, x16, x24, x32, x40) + W6 * x42 =
        a0 * k + W * (a1 * k) + W2 * (a2 * k) + W3 * (a3 * k) + W4 * (a4 * k) +
          W5 * (a5 * k) := by
    refine ⟨⟨b0, b1, b2, b3, b4, b5⟩, by clear * - c5 hk; omega, ?_⟩
    simp only [val6]
    clear * - e0 e1 e2 e3 e4 e5
    omega
  subst hx43
  obtain ⟨hl, j, hj⟩ := foldCarry_spec _ _ _ _ _ _ _ h1.1 h1.2.1
  exact ⟨hl, j, by rw [key]; exact hj.trans h1.2.2⟩


/-- `Normalize` returns the canonical representative: the value modulo p. It
adds `225114369` and keeps the sum exactly when that addition carries out,
which happens exactly when the input is at least p. -/
theorem fieldNormalize_spec (f0 f1 f2 f3 f4 f5 : ℕ) (hf : lt6 (f0, f1, f2, f3, f4, f5)) :
    lt6 (Gen.fieldNormalize f0 f1 f2 f3 f4 f5) ∧
      val6 (Gen.fieldNormalize f0 f1 f2 f3 f4 f5) = val6 (f0, f1, f2, f3, f4, f5) % P := by
  unfold Gen.fieldNormalize
  lift_lets
  let_intros
  have h1 : lt6 (x1, x3, x5, x7, x9, x11) ∧ x12 ≤ 1 ∧
      val6 (x1, x3, x5, x7, x9, x11) + W6 * x12 = val6 (f0, f1, f2, f3, f4, f5) + 225114369 := by
    simp only [lt6, val6, addLo, addCy] at *
    omega
  have e0 : x16 = if x12 = 1 then x1 else f0 := by
    rw [hx16, hx15, hx14, hx13]
    exact select hf.1 h1.1.1 h1.2.1
  have e1 : x19 = if x12 = 1 then x3 else f1 := by
    rw [hx19, hx18, hx17, hx13]
    exact select hf.2.1 h1.1.2.1 h1.2.1
  have e2 : x22 = if x12 = 1 then x5 else f2 := by
    rw [hx22, hx21, hx20, hx13]
    exact select hf.2.2.1 h1.1.2.2.1 h1.2.1
  have e3 : x25 = if x12 = 1 then x7 else f3 := by
    rw [hx25, hx24, hx23, hx13]
    exact select hf.2.2.2.1 h1.1.2.2.2.1 h1.2.1
  have e4 : x28 = if x12 = 1 then x9 else f4 := by
    rw [hx28, hx27, hx26, hx13]
    exact select hf.2.2.2.2.1 h1.1.2.2.2.2.1 h1.2.1
  have e5 : x31 = if x12 = 1 then x11 else f5 := by
    rw [hx31, hx30, hx29, hx13]
    exact select hf.2.2.2.2.2 h1.1.2.2.2.2.2 h1.2.1
  clear_hx
  simp only [lt6, val6] at *
  by_cases hc : x12 = 1
  · simp only [hc, if_true] at e0 e1 e2 e3 e4 e5
    subst e0 e1 e2 e3 e4 e5
    omega
  · simp only [hc, if_false] at e0 e1 e2 e3 e4 e5
    subst e0 e1 e2 e3 e4 e5
    omega

end K384.Limbs
