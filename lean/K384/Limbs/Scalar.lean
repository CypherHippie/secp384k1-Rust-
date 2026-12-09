import K384.Limbs.Field

/-! The scalar operations of `scalar.go`: arithmetic modulo the group order n.
A scalar is always fully reduced, so each theorem gives the exact value of the
result, as a remainder modulo n. -/
namespace K384.Limbs
open K384.Limbs.Tactic

/-- The group order n. -/
scoped notation "N" =>
  (39402006196394479212279040100143613805079739270465446667936682723679618064617571204851907667081150316074316824710257 : ℕ)

/-- 2^384 - n, the 193-bit constant `scalarD` that the reduction folds with. -/
scoped notation "D" =>
  (11610680566103706879639406562358587803765324732311165596559 : ℕ)

/-- A value below n that differs from `v` by a multiple of n is `v % n`. -/
theorem mod_unique {r v k : ℕ} (h : r + N * k = v) (hr : r < N) : r = v % N := by
  subst h
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem select0 {x y c : ℕ} (hx : x < W) (hy : y < W) (hc : c = 0) :
    lxor x (land (wneg c) (lxor x y)) = x := by
  rw [select hx hy (by omega), if_neg (by omega)]

theorem select1 {x y c : ℕ} (hx : x < W) (hy : y < W) (hc : c = 1) :
    lxor x (land (wneg c) (lxor x y)) = y := by
  rw [select hx hy (by omega), if_pos hc]

/-- An addition whose sum fits a word returns the sum. -/
theorem addLo_exact {x a b : ℕ} (h : x = addLo a b 0) (hlt : a + b < W) : x = a + b := by
  subst h
  simp only [addLo]
  omega

/-- One `mulAdd(x, y, a, c)`: the word `r` and the carry `c'` hold
`x * y + a + c`. -/
theorem mulAdd_step {x y a c v1 v2 v3 v4 v5 r v7 c' : ℕ}
    (h1 : v1 = mulHi x y) (h2 : v2 = mulLo x y) (h3 : v3 = addLo v2 a 0)
    (h4 : v4 = addCy v2 a 0) (h5 : v5 = wadd v1 v4) (h6 : r = addLo v3 c 0)
    (h7 : v7 = addCy v3 c 0) (h8 : c' = wadd v5 v7)
    (hx : x < W) (hy : y < W) (ha : a < W) (hc : c < W) :
    r < W ∧ c' < W ∧ r + W * c' = x * y + a + c := by
  have e1 := mul_pair h1 h2
  have b2 := mulLo_lt' h2
  have e3 := add_pair h3 h4
  have b3 := addLo_lt' h3
  have e6 := add_pair h6 h7
  have b6 := addLo_lt' h6
  have p := mul_le hx hy
  simp only [wadd] at h5 h8
  clear h1 h2 h3 h4 h6 h7
  generalize x * y = q at *
  have z4 : v4 ≤ 1 := by omega
  have z7 : v7 ≤ 1 := by omega
  have e5 : v5 = v1 + v4 := by omega
  have e8 : c' = v5 + v7 := by omega
  refine ⟨b6, ?_, ?_⟩ <;> omega

/-- The first three `mulAdd` calls of a fold row: `m` times the low three limbs
of `scalarD`, added to three limbs. -/
theorem mulAdd3 {m i0 i1 i2 a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ}
    (h1 : a1 = mulHi m 14536726169443758991) (h2 : a2 = mulLo m 14536726169443758991) (h3 : a3 = addLo a2 i0 0) (h4 : a4 = addCy a2 i0 0) (h5 : a5 = wadd a1 a4) (h6 : a6 = addLo a3 0 0) (h7 : a7 = addCy a3 0 0) (h8 : a8 = wadd a5 a7) (h9 : b1 = mulHi m 18202729220646560430) (h10 : b2 = mulLo m 18202729220646560430) (h11 : b3 = addLo b2 i1 0) (h12 : b4 = addCy b2 i1 0) (h13 : b5 = wadd b1 b4) (h14 : b6 = addLo b3 a8 0) (h15 : b7 = addCy b3 a8 0) (h16 : b8 = wadd b5 b7) (h17 : c1 = mulHi m 15673979462933014732) (h18 : c2 = mulLo m 15673979462933014732) (h19 : c3 = addLo c2 i2 0) (h20 : c4 = addCy c2 i2 0) (h21 : c5 = wadd c1 c4) (h22 : c6 = addLo c3 b8 0) (h23 : c7 = addCy c3 b8 0) (h24 : c8 = wadd c5 c7)
    (hm : m < W) (ha0 : i0 < W) (ha1 : i1 < W) (ha2 : i2 < W) :
    a6 < W ∧ b6 < W ∧ c6 < W ∧ c8 < W ∧
      a6 + W * b6 + W2 * c6 + W3 * c8 =
        i0 + W * i1 + W2 * i2 + m * 5333578830717026115803617139150921387662969287847131083663 := by
  obtain ⟨r0, k0, e0⟩ := mulAdd_step h1 h2 h3 h4 h5 h6 h7 h8 hm (by norm_num) ha0 (by norm_num)
  obtain ⟨r1, k1, e1⟩ := mulAdd_step h9 h10 h11 h12 h13 h14 h15 h16 hm (by norm_num) ha1 k0
  obtain ⟨r2, k2, e2⟩ := mulAdd_step h17 h18 h19 h20 h21 h22 h23 h24 hm (by norm_num) ha2 k1
  refine ⟨r0, r1, r2, k2, ?_⟩
  clear * - e0 e1 e2
  omega

/-- The four `mulAdd` calls of a fold row: `m * scalarD` added to four limbs.
The carry out is at most 2, because the top limb of `scalarD` is 1. -/
theorem mulAdd4 {m i0 i1 i2 i3 a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 c1 c2 c3 c4 c5 c6 c7 c8 d1 d2 d3 d4 d5 d6 d7 d8 : ℕ}
    (h1 : a1 = mulHi m 14536726169443758991) (h2 : a2 = mulLo m 14536726169443758991) (h3 : a3 = addLo a2 i0 0) (h4 : a4 = addCy a2 i0 0) (h5 : a5 = wadd a1 a4) (h6 : a6 = addLo a3 0 0) (h7 : a7 = addCy a3 0 0) (h8 : a8 = wadd a5 a7) (h9 : b1 = mulHi m 18202729220646560430) (h10 : b2 = mulLo m 18202729220646560430) (h11 : b3 = addLo b2 i1 0) (h12 : b4 = addCy b2 i1 0) (h13 : b5 = wadd b1 b4) (h14 : b6 = addLo b3 a8 0) (h15 : b7 = addCy b3 a8 0) (h16 : b8 = wadd b5 b7) (h17 : c1 = mulHi m 15673979462933014732) (h18 : c2 = mulLo m 15673979462933014732) (h19 : c3 = addLo c2 i2 0) (h20 : c4 = addCy c2 i2 0) (h21 : c5 = wadd c1 c4) (h22 : c6 = addLo c3 b8 0) (h23 : c7 = addCy c3 b8 0) (h24 : c8 = wadd c5 c7) (h25 : d1 = mulHi m 1) (h26 : d2 = mulLo m 1) (h27 : d3 = addLo d2 i3 0) (h28 : d4 = addCy d2 i3 0) (h29 : d5 = wadd d1 d4) (h30 : d6 = addLo d3 c8 0) (h31 : d7 = addCy d3 c8 0) (h32 : d8 = wadd d5 d7)
    (hm : m < W) (ha0 : i0 < W) (ha1 : i1 < W) (ha2 : i2 < W) (ha3 : i3 < W) :
    a6 < W ∧ b6 < W ∧ c6 < W ∧ d6 < W ∧ d8 ≤ 2 ∧
      a6 + W * b6 + W2 * c6 + W3 * d6 + W4 * d8 =
        i0 + W * i1 + W2 * i2 + W3 * i3 + m * D := by
  obtain ⟨r0, r1, r2, k2, e⟩ := mulAdd3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 hm ha0 ha1 ha2
  obtain ⟨r3, k3, e3⟩ := mulAdd_step h25 h26 h27 h28 h29 h30 h31 h32 hm (by norm_num) ha3 k2
  refine ⟨r0, r1, r2, r3, ?_, ?_⟩
  · clear * - e3 hm ha3 k2 r3
    omega
  · clear * - e e3
    omega

/-- `addD` returns `a + m * scalarD` as six words and a carry bit. -/
theorem addD_spec {r : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} {a0 a1 a2 a3 a4 a5 m : ℕ}
    (hr : r = Gen.addD a0 a1 a2 a3 a4 a5 m) (ha : lt6 (a0, a1, a2, a3, a4, a5)) (hm : m < W) :
    lt6 (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1) ∧ r.2.2.2.2.2.2 ≤ 1 ∧
      val6 (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1) + W6 * r.2.2.2.2.2.2 =
        val6 (a0, a1, a2, a3, a4, a5) + m * D := by
  subst hr
  unfold Gen.addD
  lift_lets
  let_intros
  simp only [lt6, val6] at ha ⊢
  have_hx q := mulAdd4 1 32 hm ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1
  obtain ⟨r0, r1, r2, r3, k, e⟩ := q
  have e4 := add_pair hx33 hx34
  have r4 := addLo_lt' hx33
  have e5 := add_pair hx35 hx36
  have r5 := addLo_lt' hx35
  have k4 : x34 ≤ 1 := by clear * - e4 ha k; omega
  have k5 : x36 ≤ 1 := by clear * - e5 ha k4; omega
  refine ⟨⟨r0, r1, r2, r3, r4, r5⟩, k5, ?_⟩
  clear * - e e4 e5
  omega

/-- `reduceOnce` reduces the 385-bit value `(top, s)`, which must be below
`2n`, to its remainder modulo n. -/
theorem scalarReduceOnce_spec {r : T6} {s0 s1 s2 s3 s4 s5 top : ℕ}
    (hr : r = Gen.scalarReduceOnce s0 s1 s2 s3 s4 s5 top) (hs : lt6 (s0, s1, s2, s3, s4, s5))
    (ht : top ≤ 1) (hv : val6 (s0, s1, s2, s3, s4, s5) + W6 * top < 2 * N) :
    lt6 r ∧ val6 r = (val6 (s0, s1, s2, s3, s4, s5) + W6 * top) % N := by
  subst hr
  unfold Gen.scalarReduceOnce
  lift_lets
  let_intros
  obtain ⟨hl, hc, he⟩ := addD_spec hx1 hs (by norm_num)
  obtain ⟨u0, u1, u2, u3, u4, u5, c⟩ := x1
  dsimp only at *
  have hb := lor_bit hc ht
  rw [← hx2] at hb
  have h2 : (x2 = 0 ∧ c = 0 ∧ top = 0) ∨ (x2 = 1 ∧ (c = 1 ∨ top = 1)) := by
    clear * - hb hc ht
    split at hb <;> omega
  simp only [lt6] at hs hl
  rcases h2 with ⟨h, hc0, ht0⟩ | ⟨h, hct⟩
  · -- No carry and no top bit: the value is below n and is kept.
    have e0 : x6 = s0 := by
      rw [hx6, hx5, hx4, hx3]
      exact select0 hs.1 hl.1 h
    have e1 : x9 = s1 := by
      rw [hx9, hx8, hx7, hx3]
      exact select0 hs.2.1 hl.2.1 h
    have e2 : x12 = s2 := by
      rw [hx12, hx11, hx10, hx3]
      exact select0 hs.2.2.1 hl.2.2.1 h
    have e3 : x15 = s3 := by
      rw [hx15, hx14, hx13, hx3]
      exact select0 hs.2.2.2.1 hl.2.2.2.1 h
    have e4 : x18 = s4 := by
      rw [hx18, hx17, hx16, hx3]
      exact select0 hs.2.2.2.2.1 hl.2.2.2.2.1 h
    have e5 : x21 = s5 := by
      rw [hx21, hx20, hx19, hx3]
      exact select0 hs.2.2.2.2.2 hl.2.2.2.2.2 h
    subst e0 e1 e2 e3 e4 e5
    refine ⟨hs, mod_unique (k := 0) ?_ ?_⟩ <;>
    · simp only [val6] at *
      clear * - hs hl hc0 ht0 he hv
      omega
  · -- The value is at least n: the sum with `scalarD` is the value minus n.
    have e0 : x6 = u0 := by
      rw [hx6, hx5, hx4, hx3]
      exact select1 hs.1 hl.1 h
    have e1 : x9 = u1 := by
      rw [hx9, hx8, hx7, hx3]
      exact select1 hs.2.1 hl.2.1 h
    have e2 : x12 = u2 := by
      rw [hx12, hx11, hx10, hx3]
      exact select1 hs.2.2.1 hl.2.2.1 h
    have e3 : x15 = u3 := by
      rw [hx15, hx14, hx13, hx3]
      exact select1 hs.2.2.2.1 hl.2.2.2.1 h
    have e4 : x18 = u4 := by
      rw [hx18, hx17, hx16, hx3]
      exact select1 hs.2.2.2.2.1 hl.2.2.2.2.1 h
    have e5 : x21 = u5 := by
      rw [hx21, hx20, hx19, hx3]
      exact select1 hs.2.2.2.2.2 hl.2.2.2.2.2 h
    subst e0 e1 e2 e3 e4 e5
    refine ⟨hl, mod_unique (k := 1) ?_ ?_⟩ <;>
    · simp only [val6] at *
      clear * - hs hl hc ht hct he hv
      omega

/-- `Add` returns the sum modulo n of two reduced scalars. -/
theorem scalarAdd_spec (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ)
    (ha : lt6 (a0, a1, a2, a3, a4, a5)) (hb : lt6 (b0, b1, b2, b3, b4, b5))
    (ha' : val6 (a0, a1, a2, a3, a4, a5) < N) (hb' : val6 (b0, b1, b2, b3, b4, b5) < N) :
    lt6 (Gen.scalarAdd a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5) ∧
      val6 (Gen.scalarAdd a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5) =
        (val6 (a0, a1, a2, a3, a4, a5) + val6 (b0, b1, b2, b3, b4, b5)) % N := by
  unfold Gen.scalarAdd
  lift_lets
  let_intros
  have h1 : lt6 (x1, x3, x5, x7, x9, x11) ∧ x12 ≤ 1 ∧
      val6 (x1, x3, x5, x7, x9, x11) + W6 * x12 =
        val6 (a0, a1, a2, a3, a4, a5) + val6 (b0, b1, b2, b3, b4, b5) := by
    simp only [lt6, val6] at ha hb ⊢
    have e0 := add_pair hx1 hx2
    have e1 := add_pair hx3 hx4
    have e2 := add_pair hx5 hx6
    have e3 := add_pair hx7 hx8
    have e4 := add_pair hx9 hx10
    have e5 := add_pair hx11 hx12
    have r0 := addLo_lt' hx1
    have r1 := addLo_lt' hx3
    have r2 := addLo_lt' hx5
    have r3 := addLo_lt' hx7
    have r4 := addLo_lt' hx9
    have r5 := addLo_lt' hx11
    have k0 : x2 ≤ 1 := by clear * - e0 ha hb; omega
    have k1 : x4 ≤ 1 := by clear * - e1 ha hb k0; omega
    have k2 : x6 ≤ 1 := by clear * - e2 ha hb k1; omega
    have k3 : x8 ≤ 1 := by clear * - e3 ha hb k2; omega
    have k4 : x10 ≤ 1 := by clear * - e4 ha hb k3; omega
    have k5 : x12 ≤ 1 := by clear * - e5 ha hb k4; omega
    refine ⟨⟨r0, r1, r2, r3, r4, r5⟩, k5, ?_⟩
    clear * - e0 e1 e2 e3 e4 e5
    omega
  have h := scalarReduceOnce_spec hx13 h1.1 h1.2.1 (by rw [h1.2.2]; omega)
  rw [h1.2.2] at h
  exact h

theorem keep0 {x c : ℕ} (hx : x < W) (hc : c = 0) : land x (wneg c) = 0 := by
  rw [keep hx (by omega), if_neg (by omega)]

theorem keep1 {x c : ℕ} (hx : x < W) (hc : c = 1) : land x (wneg c) = x := by
  rw [keep hx (by omega), if_pos hc]

/-- `Negate` returns `n - a` for a nonzero reduced scalar and zero for zero. -/
theorem scalarNeg_spec (a0 a1 a2 a3 a4 a5 : ℕ) (ha : lt6 (a0, a1, a2, a3, a4, a5))
    (ha' : val6 (a0, a1, a2, a3, a4, a5) < N) :
    lt6 (Gen.scalarNeg a0 a1 a2 a3 a4 a5) ∧
      val6 (Gen.scalarNeg a0 a1 a2 a3 a4 a5) = (N - val6 (a0, a1, a2, a3, a4, a5)) % N := by
  unfold Gen.scalarNeg
  lift_lets
  let_intros
  simp only [lt6] at ha
  have o1 := lor_word ha.1 ha.2.1
  rw [← hx1] at o1
  have o2 := lor_word o1.1 ha.2.2.1
  rw [← hx2] at o2
  have o3 := lor_word o2.1 ha.2.2.2.1
  rw [← hx3] at o3
  have o4 := lor_word o3.1 ha.2.2.2.2.1
  rw [← hx4] at o4
  have o5 := lor_word o4.1 ha.2.2.2.2.2
  rw [← hx5] at o5
  have hbit := nonzero_bit o5.1
  rw [← hx6, ← hx7, ← hx8] at hbit
  have t0 := sub_step hx10 hx11 (by norm_num) ha.1 (by omega)
  have t1 := sub_step hx12 hx13 (by norm_num) ha.2.1 (by omega)
  have t2 := sub_step hx14 hx15 (by norm_num) ha.2.2.1 (by omega)
  have t3 := sub_step hx16 hx17 (by norm_num) ha.2.2.2.1 (by omega)
  have t4 := sub_step hx18 hx19 (by norm_num) ha.2.2.2.2.1 (by omega)
  have t5 := sub_step hx20 rfl (by norm_num) ha.2.2.2.2.2 (by omega)
  have nz_iff : x5 = 0 ↔ (a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0) := by
    rw [o5.2, o4.2, o3.2, o2.2, o1.2]
    simp only [and_assoc]
  obtain ⟨e0, b0, w0⟩ := t0
  obtain ⟨e1, b1, w1⟩ := t1
  obtain ⟨e2, b2, w2⟩ := t2
  obtain ⟨e3, b3, w3⟩ := t3
  obtain ⟨e4, b4, w4⟩ := t4
  obtain ⟨e5, b5, w5⟩ := t5
  generalize subBw 18446744073709551615 a5 x19 = w at e5 w5
  by_cases hz : x5 = 0
  · have h8 : x8 = 0 := by rw [hbit, if_pos hz]
    have f0 : x21 = 0 := by rw [hx21, hx9]; exact keep0 b0 h8
    have f1 : x22 = 0 := by rw [hx22, hx9]; exact keep0 b1 h8
    have f2 : x23 = 0 := by rw [hx23, hx9]; exact keep0 b2 h8
    have f3 : x24 = 0 := by rw [hx24, hx9]; exact keep0 b3 h8
    have f4 : x25 = 0 := by rw [hx25, hx9]; exact keep0 b4 h8
    have f5 : x26 = 0 := by rw [hx26, hx9]; exact keep0 b5 h8
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := nz_iff.mp hz
    subst f0 f1 f2 f3 f4 f5
    exact ⟨by simp [lt6], by simp [val6]⟩
  · have h8 : x8 = 1 := by rw [hbit, if_neg hz]
    have f0 : x21 = x10 := by rw [hx21, hx9]; exact keep1 b0 h8
    have f1 : x22 = x12 := by rw [hx22, hx9]; exact keep1 b1 h8
    have f2 : x23 = x14 := by rw [hx23, hx9]; exact keep1 b2 h8
    have f3 : x24 = x16 := by rw [hx24, hx9]; exact keep1 b3 h8
    have f4 : x25 = x18 := by rw [hx25, hx9]; exact keep1 b4 h8
    have f5 : x26 = x20 := by rw [hx26, hx9]; exact keep1 b5 h8
    subst f0 f1 f2 f3 f4 f5
    have nz : 0 < val6 (a0, a1, a2, a3, a4, a5) := by
      by_contra hc
      simp only [val6] at hc
      exact hz (nz_iff.mpr (by clear * - hc; omega))
    have E : val6 (x21, x22, x23, x24, x25, x26) + val6 (a0, a1, a2, a3, a4, a5) = N + W6 * w := by
      simp only [val6]
      clear * - e0 e1 e2 e3 e4 e5
      omega
    have hT := val6_lt (t := (x21, x22, x23, x24, x25, x26)) ⟨b0, b1, b2, b3, b4, b5⟩
    refine ⟨⟨b0, b1, b2, b3, b4, b5⟩, ?_⟩
    clear * - E hT ha' nz w5
    generalize val6 (x21, x22, x23, x24, x25, x26) = T at *
    generalize val6 (a0, a1, a2, a3, a4, a5) = A at *
    have hw : w = 0 := by omega
    subst hw
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- `Sub` returns the difference modulo n of two reduced scalars. -/
theorem scalarSub_spec (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ)
    (ha : lt6 (a0, a1, a2, a3, a4, a5)) (hb : lt6 (b0, b1, b2, b3, b4, b5))
    (ha' : val6 (a0, a1, a2, a3, a4, a5) < N) (hb' : val6 (b0, b1, b2, b3, b4, b5) < N) :
    lt6 (Gen.scalarSub a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5) ∧
      val6 (Gen.scalarSub a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5) =
        (val6 (a0, a1, a2, a3, a4, a5) + N - val6 (b0, b1, b2, b3, b4, b5)) % N := by
  unfold Gen.scalarSub
  lift_lets
  let_intros
  obtain ⟨nl, nv⟩ := scalarNeg_spec b0 b1 b2 b3 b4 b5 hb hb'
  rw [← hx1] at nl nv
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := x1
  have nlt : val6 (n0, n1, n2, n3, n4, n5) < N := by
    rw [nv]
    exact Nat.mod_lt _ (by norm_num)
  obtain ⟨sl, sv⟩ := scalarAdd_spec a0 a1 a2 a3 a4 a5 n0 n1 n2 n3 n4 n5 ha nl ha' nlt
  dsimp only at hx2
  rw [← hx2] at sl sv
  obtain ⟨o0, o1, o2, o3, o4, o5⟩ := x2
  refine ⟨sl, ?_⟩
  dsimp only
  rw [sv, nv, Nat.add_mod_mod]
  congr 1
  omega

set_option maxHeartbeats 1000000 in
/-- `reduceWide` returns the 768-bit value `t` modulo n. Two rounds fold the
high limbs with `2^384 = scalarD (mod n)`, two calls of `addD` fold what is
left above 2^384, and `reduceOnce` subtracts n one last time if needed. -/
theorem scalarReduceWide_spec (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 : ℕ)
    (ht : lt12 (t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11)) :
    lt6 (Gen.scalarReduceWide t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11) ∧
      val6 (Gen.scalarReduceWide t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11) =
        val12 (t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11) % N := by
  unfold Gen.scalarReduceWide
  lift_lets
  let_intros
  simp only [lt12, lt6] at ht
  obtain ⟨⟨bt0, bt1, bt2, bt3, bt4, bt5⟩, bt6, bt7, bt8, bt9, bt10, bt11⟩ := ht
  have_hx q1 := mulAdd4 1 32 bt6 bt0 bt1 bt2 bt3
  obtain ⟨bx6, bx14, bx22, bx30, bx32, ex1⟩ := q1
  have ex33 := add_pair hx33 hx34
  have bx33 := addLo_lt' hx33
  have bx34 : x34 ≤ 1 := by clear * - ex33 bt4 bx32; omega
  have ex35 := add_pair hx35 hx36
  have bx35 := addLo_lt' hx35
  have bx36 : x36 ≤ 1 := by clear * - ex35 bt5 bx34; omega
  have ex37 := add_pair hx37 hx38
  have bx37 := addLo_lt' hx37
  have bx38 : x38 ≤ 1 := by clear * - ex37 bx36; omega
  have ex39 := add_pair hx39 hx40
  have bx39 := addLo_lt' hx39
  have bx40 : x40 ≤ 1 := by clear * - ex39 bx38; omega
  have ex41 := add_pair hx41 hx42
  have bx41 := addLo_lt' hx41
  have bx42 : x42 ≤ 1 := by clear * - ex41 bx40; omega
  have ex43 : x43 = 0 + x42 := addLo_exact hx43 (by clear * - bx42; omega)
  have bx43 : x43 ≤ 1 := by clear * - ex43 bx42; omega
  have_hx q44 := mulAdd4 44 32 bt7 bx14 bx22 bx30 bx33
  obtain ⟨bx49, bx57, bx65, bx73, bx75, ex44⟩ := q44
  have ex76 := add_pair hx76 hx77
  have bx76 := addLo_lt' hx76
  have bx77 : x77 ≤ 1 := by clear * - ex76 bx35 bx75; omega
  have ex78 := add_pair hx78 hx79
  have bx78 := addLo_lt' hx78
  have bx79 : x79 ≤ 1 := by clear * - ex78 bx37 bx77; omega
  have ex80 := add_pair hx80 hx81
  have bx80 := addLo_lt' hx80
  have bx81 : x81 ≤ 1 := by clear * - ex80 bx39 bx79; omega
  have ex82 := add_pair hx82 hx83
  have bx82 := addLo_lt' hx82
  have bx83 : x83 ≤ 1 := by clear * - ex82 bx41 bx81; omega
  have ex84 : x84 = x43 + x83 := addLo_exact hx84 (by clear * - bx43 bx83; omega)
  have bx84 : x84 ≤ 2 := by clear * - ex84 bx43 bx83; omega
  have_hx q85 := mulAdd4 85 32 bt8 bx57 bx65 bx73 bx76
  obtain ⟨bx90, bx98, bx106, bx114, bx116, ex85⟩ := q85
  have ex117 := add_pair hx117 hx118
  have bx117 := addLo_lt' hx117
  have bx118 : x118 ≤ 1 := by clear * - ex117 bx78 bx116; omega
  have ex119 := add_pair hx119 hx120
  have bx119 := addLo_lt' hx119
  have bx120 : x120 ≤ 1 := by clear * - ex119 bx80 bx118; omega
  have ex121 := add_pair hx121 hx122
  have bx121 := addLo_lt' hx121
  have bx122 : x122 ≤ 1 := by clear * - ex121 bx82 bx120; omega
  have ex123 : x123 = x84 + x122 := addLo_exact hx123 (by clear * - bx84 bx122; omega)
  have bx123 : x123 ≤ 3 := by clear * - ex123 bx84 bx122; omega
  have_hx q124 := mulAdd4 124 32 bt9 bx98 bx106 bx114 bx117
  obtain ⟨bx129, bx137, bx145, bx153, bx155, ex124⟩ := q124
  have ex156 := add_pair hx156 hx157
  have bx156 := addLo_lt' hx156
  have bx157 : x157 ≤ 1 := by clear * - ex156 bx119 bx155; omega
  have ex158 := add_pair hx158 hx159
  have bx158 := addLo_lt' hx158
  have bx159 : x159 ≤ 1 := by clear * - ex158 bx121 bx157; omega
  have ex160 : x160 = x123 + x159 := addLo_exact hx160 (by clear * - bx123 bx159; omega)
  have bx160 : x160 ≤ 4 := by clear * - ex160 bx123 bx159; omega
  have_hx q161 := mulAdd4 161 32 bt10 bx137 bx145 bx153 bx156
  obtain ⟨bx166, bx174, bx182, bx190, bx192, ex161⟩ := q161
  have ex193 := add_pair hx193 hx194
  have bx193 := addLo_lt' hx193
  have bx194 : x194 ≤ 1 := by clear * - ex193 bx158 bx192; omega
  have ex195 : x195 = x160 + x194 := addLo_exact hx195 (by clear * - bx160 bx194; omega)
  have bx195 : x195 ≤ 5 := by clear * - ex195 bx160 bx194; omega
  have_hx q196 := mulAdd4 196 32 bt11 bx174 bx182 bx190 bx193
  obtain ⟨bx201, bx209, bx217, bx225, bx227, ex196⟩ := q196
  have ex228 : x228 = x195 + x227 := addLo_exact hx228 (by clear * - bx195 bx227; omega)
  have bx228 : x228 ≤ 7 := by clear * - ex228 bx195 bx227; omega
  have R1 : x6 + W * x49 + W2 * x90 + W3 * x129 + W4 * x166 + W5 * x201 + W6 * (x209 + W * x217 + W2 * x225 + W3 * x228) =
      t0 + W * t1 + W2 * t2 + W3 * t3 + W4 * t4 + W5 * t5 + D * (t6 + W * t7 + W2 * t8 + W3 * t9 + W4 * t10 + W5 * t11) := by
    clear * - ex1 ex33 ex35 ex37 ex39 ex41 ex43 ex44 ex76 ex78 ex80 ex82 ex84 ex85 ex117 ex119 ex121 ex123 ex124 ex156 ex158 ex160 ex161 ex193 ex195 ex196 ex228
    omega
  have_hx q229 := mulAdd4 229 32 bx209 bx6 bx49 bx90 bx129
  obtain ⟨bx234, bx242, bx250, bx258, bx260, ex229⟩ := q229
  have ex261 := add_pair hx261 hx262
  have bx261 := addLo_lt' hx261
  have bx262 : x262 ≤ 1 := by clear * - ex261 bx166 bx260; omega
  have ex263 := add_pair hx263 hx264
  have bx263 := addLo_lt' hx263
  have bx264 : x264 ≤ 1 := by clear * - ex263 bx201 bx262; omega
  have ex265 : x265 = 0 + x264 := addLo_exact hx265 (by clear * - bx264; omega)
  have bx265 : x265 ≤ 1 := by clear * - ex265 bx264; omega
  have_hx q266 := mulAdd4 266 32 bx217 bx242 bx250 bx258 bx261
  obtain ⟨bx271, bx279, bx287, bx295, bx297, ex266⟩ := q266
  have ex298 := add_pair hx298 hx299
  have bx298 := addLo_lt' hx298
  have bx299 : x299 ≤ 1 := by clear * - ex298 bx263 bx297; omega
  have ex300 : x300 = x265 + x299 := addLo_exact hx300 (by clear * - bx265 bx299; omega)
  have bx300 : x300 ≤ 2 := by clear * - ex300 bx265 bx299; omega
  have_hx q301 := mulAdd4 301 32 bx225 bx279 bx287 bx295 bx298
  obtain ⟨bx306, bx314, bx322, bx330, bx332, ex301⟩ := q301
  have ex333 : x333 = x300 + x332 := addLo_exact hx333 (by clear * - bx300 bx332; omega)
  have bx333 : x333 ≤ 4 := by clear * - ex333 bx300 bx332; omega
  have_hx q334 := mulAdd3 334 24 (by clear * - bx228; omega) bx314 bx322 bx330
  obtain ⟨bx339, bx347, bx355, bx357W, ex334⟩ := q334
  have bx357 : x357 ≤ 8 := by clear * - ex334 bx228 bx314 bx322 bx330 bx339 bx347 bx355; omega
  have ex360 : x360 = x228 + x333 + x357 := by
    simp only [mulLo, addLo] at hx358 hx359 hx360
    clear * - hx358 hx359 hx360 bx228 bx333 bx357
    omega
  have bx360 : x360 ≤ 19 := by clear * - ex360 bx228 bx333 bx357; omega
  have R2 : x234 + W * x271 + W2 * x306 + W3 * x339 + W4 * x347 + W5 * x355 + W6 * x360 =
      x6 + W * x49 + W2 * x90 + W3 * x129 + W4 * x166 + W5 * x201 + D * (x209 + W * x217 + W2 * x225 + W3 * x228) := by
    clear * - ex229 ex261 ex263 ex265 ex266 ex298 ex300 ex301 ex333 ex334 ex360
    omega
  obtain ⟨l3, c3, e3⟩ := addD_spec hx361 ⟨bx234, bx271, bx306, bx339, bx347, bx355⟩ (by clear * - bx360; omega)
  obtain ⟨l4, c4, e4⟩ := addD_spec hx362 l3 (by clear * - c3; omega)
  have v3 := val6_lt l3
  have v4 := val6_lt l4
  have vb := val6_lt (t := (x234, x271, x306, x339, x347, x355)) ⟨bx234, bx271, bx306, bx339, bx347, bx355⟩
  have hR2 : val6 (x234, x271, x306, x339, x347, x355) + W6 * x360 =
      val6 (x6, x49, x90, x129, x166, x201) + D * (x209 + W * x217 + W2 * x225 + W3 * x228) := R2
  have hR1 : val6 (x6, x49, x90, x129, x166, x201) + W6 * (x209 + W * x217 + W2 * x225 + W3 * x228) + N * val6 (t6, t7, t8, t9, t10, t11) =
      val12 (t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11) := by
    simp only [val12, val6]
    clear * - R1
    omega
  obtain ⟨l5, e5⟩ := scalarReduceOnce_spec hx363 l4 (by norm_num) (by clear * - v4; omega)
  refine ⟨l5, ?_⟩
  rw [e5]
  clear * - e3 e4 v3 v4 vb hR1 hR2 bx360 c3 c4
  generalize val6 (x362.1, x362.2.1, x362.2.2.1, x362.2.2.2.1, x362.2.2.2.2.1, x362.2.2.2.2.2.1) = V4 at *
  generalize val6 (x361.1, x361.2.1, x361.2.2.1, x361.2.2.2.1, x361.2.2.2.2.1, x361.2.2.2.2.2.1) = V3 at *
  generalize val6 (x234, x271, x306, x339, x347, x355) = VB at *
  generalize val6 (x6, x49, x90, x129, x166, x201) = VA at *
  generalize x209 + W * x217 + W2 * x225 + W3 * x228 = HA at *
  generalize val6 (t6, t7, t8, t9, t10, t11) = HT at *
  generalize val12 (t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11) = V at *
  have z4 : x362.2.2.2.2.2.2 = 0 := by omega
  rw [z4] at e4
  have key : V4 + N * (HT + HA + x360 + x361.2.2.2.2.2.2) = V := by omega
  rw [← key, Nat.mul_zero, Nat.add_zero, Nat.add_mul_mod_self_left]

/-- `Mul` returns the product modulo n. -/
theorem scalarMul_spec (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ)
    (ha : lt6 (a0, a1, a2, a3, a4, a5)) (hb : lt6 (b0, b1, b2, b3, b4, b5)) :
    lt6 (Gen.scalarMul a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5) ∧
      val6 (Gen.scalarMul a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5) =
        val6 (a0, a1, a2, a3, a4, a5) * val6 (b0, b1, b2, b3, b4, b5) % N := by
  unfold Gen.scalarMul
  lift_lets
  let_intros
  obtain ⟨hl, hv⟩ := mul6_spec a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 ha hb
  rw [← hx1] at hl hv
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11⟩ := x1
  dsimp only at hx2
  have h := scalarReduceWide_spec u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 hl
  rw [← hx2, hv] at h
  obtain ⟨o0, o1, o2, o3, o4, o5⟩ := x2
  exact h

/-- `Square` returns the square modulo n. -/
theorem scalarSqr_spec (a0 a1 a2 a3 a4 a5 : ℕ) (ha : lt6 (a0, a1, a2, a3, a4, a5)) :
    lt6 (Gen.scalarSqr a0 a1 a2 a3 a4 a5) ∧
      val6 (Gen.scalarSqr a0 a1 a2 a3 a4 a5) =
        val6 (a0, a1, a2, a3, a4, a5) * val6 (a0, a1, a2, a3, a4, a5) % N := by
  unfold Gen.scalarSqr
  lift_lets
  let_intros
  obtain ⟨hl, hv⟩ := sqr6_spec a0 a1 a2 a3 a4 a5 ha
  rw [← hx1] at hl hv
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11⟩ := x1
  dsimp only at hx2
  have h := scalarReduceWide_spec u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 hl
  rw [← hx2, hv] at h
  obtain ⟨o0, o1, o2, o3, o4, o5⟩ := x2
  exact h

end K384.Limbs
