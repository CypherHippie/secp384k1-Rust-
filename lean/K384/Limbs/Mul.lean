import K384.Limbs.Basic

/-! The 768-bit product `mul6` of `field.go`.

Each theorem is about a definition in `K384.Limbs.Gen`. The lemmas whose names
end in `_rel` are stated over the equations of a run of consecutive bindings,
so that one lemma serves every place where the Go code repeats the same
sequence of operations. -/
namespace K384.Limbs
open K384.Limbs.Tactic

/-- The field prime p = 2^384 - 225114369. -/
scoped notation "P" =>
  (39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627765192447 : ℕ)

/-- The limbs `t` are machine words and stand for the integer `v`. -/
def Is12 (t : T12) (v : ℕ) : Prop := lt12 t ∧ val12 t = v

/-- The limbs `t` are machine words and stand for an integer congruent to `v`
modulo p. This is the weakly reduced form that the field operations return. -/
def Rep (t : T6) (v : ℕ) : Prop := lt6 t ∧ ∃ k, val6 t + P * k = v

theorem Rep.modEq {t : T6} {v : ℕ} (h : Rep t v) : val6 t ≡ v [MOD P] := by
  obtain ⟨_, k, rfl⟩ := h
  exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr ⟨k, by omega⟩


/-- The first row of the schoolbook product: `a0` times the six limbs of `b`. -/
theorem mul_row0 {a0 b0 b1 b2 b3 b4 b5 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 : ℕ}
    (hx1 : x1 = mulHi a0 b0) (hx2 : x2 = mulLo a0 b0) (hx3 : x3 = mulHi a0 b1) (hx4 : x4 = mulLo a0 b1) (hx5 : x5 = mulHi a0 b2) (hx6 : x6 = mulLo a0 b2) (hx7 : x7 = mulHi a0 b3) (hx8 : x8 = mulLo a0 b3) (hx9 : x9 = mulHi a0 b4) (hx10 : x10 = mulLo a0 b4) (hx11 : x11 = mulHi a0 b5) (hx12 : x12 = mulLo a0 b5) (hx13 : x13 = addLo x4 x1 0) (hx14 : x14 = addCy x4 x1 0) (hx15 : x15 = addLo x6 x3 x14) (hx16 : x16 = addCy x6 x3 x14) (hx17 : x17 = addLo x8 x5 x16) (hx18 : x18 = addCy x8 x5 x16) (hx19 : x19 = addLo x10 x7 x18) (hx20 : x20 = addCy x10 x7 x18) (hx21 : x21 = addLo x12 x9 x20) (hx22 : x22 = addCy x12 x9 x20) (hx23 : x23 = wadd x11 x22)
    (ha : a0 < W) (hb : lt6 (b0, b1, b2, b3, b4, b5)) :
    x2 < W ∧ lt6 (x13, x15, x17, x19, x21, x23) ∧
      x2 + W * val6 (x13, x15, x17, x19, x21, x23) = (a0 * b0) + W * (a0 * b1) + W2 * (a0 * b2) + W3 * (a0 * b3) + W4 * (a0 * b4) + W5 * (a0 * b5) := by
  simp only [lt6, val6] at *
  have p0 := mul_le ha hb.1
  have p1 := mul_le ha hb.2.1
  have p2 := mul_le ha hb.2.2.1
  have p3 := mul_le ha hb.2.2.2.1
  have p4 := mul_le ha hb.2.2.2.2.1
  have p5 := mul_le ha hb.2.2.2.2.2
  simp only [mulHi, mulLo, addLo, addCy, wadd] at *
  omega


/-- A later row of the schoolbook product: one limb of `a` times `b`, added to
the six words carried over from the rows before. The top word of the result is
a plain sum in the Go code, and the bound shows that it cannot wrap. -/
theorem mul_row {a1 b0 b1 b2 b3 b4 b5 x13 x15 x17 x19 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 : ℕ}
    (hx24 : x24 = mulHi a1 b0) (hx25 : x25 = mulLo a1 b0) (hx26 : x26 = mulHi a1 b1) (hx27 : x27 = mulLo a1 b1) (hx28 : x28 = mulHi a1 b2) (hx29 : x29 = mulLo a1 b2) (hx30 : x30 = mulHi a1 b3) (hx31 : x31 = mulLo a1 b3) (hx32 : x32 = mulHi a1 b4) (hx33 : x33 = mulLo a1 b4) (hx34 : x34 = mulHi a1 b5) (hx35 : x35 = mulLo a1 b5) (hx36 : x36 = addLo x13 x25 0) (hx37 : x37 = addCy x13 x25 0) (hx38 : x38 = addLo x15 x27 x37) (hx39 : x39 = addCy x15 x27 x37) (hx40 : x40 = addLo x17 x29 x39) (hx41 : x41 = addCy x17 x29 x39) (hx42 : x42 = addLo x19 x31 x41) (hx43 : x43 = addCy x19 x31 x41) (hx44 : x44 = addLo x21 x33 x43) (hx45 : x45 = addCy x21 x33 x43) (hx46 : x46 = addLo x23 x35 x45) (hx47 : x47 = addCy x23 x35 x45) (hx48 : x48 = addLo x38 x24 0) (hx49 : x49 = addCy x38 x24 0) (hx50 : x50 = addLo x40 x26 x49) (hx51 : x51 = addCy x40 x26 x49) (hx52 : x52 = addLo x42 x28 x51) (hx53 : x53 = addCy x42 x28 x51) (hx54 : x54 = addLo x44 x30 x53) (hx55 : x55 = addCy x44 x30 x53) (hx56 : x56 = addLo x46 x32 x55) (hx57 : x57 = addCy x46 x32 x55) (hx58 : x58 = wadd x34 x47) (hx59 : x59 = wadd x58 x57)
    (ha : a1 < W) (hb : lt6 (b0, b1, b2, b3, b4, b5)) (ht : lt6 (x13, x15, x17, x19, x21, x23)) :
    x36 < W ∧ lt6 (x48, x50, x52, x54, x56, x59) ∧
      x36 + W * val6 (x48, x50, x52, x54, x56, x59) =
        val6 (x13, x15, x17, x19, x21, x23) + ((a1 * b0) + W * (a1 * b1) + W2 * (a1 * b2) + W3 * (a1 * b3) + W4 * (a1 * b4) + W5 * (a1 * b5)) := by
  simp only [lt6, val6] at *
  have p0 := mul_le ha hb.1
  have p1 := mul_le ha hb.2.1
  have p2 := mul_le ha hb.2.2.1
  have p3 := mul_le ha hb.2.2.2.1
  have p4 := mul_le ha hb.2.2.2.2.1
  have p5 := mul_le ha hb.2.2.2.2.2
  simp only [mulHi, mulLo, addLo, addCy, wadd] at *
  omega


/-- `mul6` returns the 768-bit product of its arguments. -/
theorem mul6_spec (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ) (ha : lt6 (a0, a1, a2, a3, a4, a5)) (hb : lt6 (b0, b1, b2, b3, b4, b5)) :
    Is12 (Gen.mul6 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5) (val6 (a0, a1, a2, a3, a4, a5) * val6 (b0, b1, b2, b3, b4, b5)) := by
  unfold Gen.mul6
  lift_lets
  let_intros
  have_hx r0 := mul_row0 1 23 ha.1 hb
  have_hx r1 := mul_row 24 36 ha.2.1 hb r0.2.1
  have_hx r2 := mul_row 60 36 ha.2.2.1 hb r1.2.1
  have_hx r3 := mul_row 96 36 ha.2.2.2.1 hb r2.2.1
  have_hx r4 := mul_row 132 36 ha.2.2.2.2.1 hb r3.2.1
  have_hx r5 := mul_row 168 36 ha.2.2.2.2.2 hb r4.2.1
  clear_hx
  simp only [Is12, lt12, val12, lt6, val6] at *
  have key : (a0 + W * a1 + W2 * a2 + W3 * a3 + W4 * a4 + W5 * a5) * (b0 + W * b1 + W2 * b2 + W3 * b3 + W4 * b4 + W5 * b5) =
      ((a0 * b0) + W * (a0 * b1) + W2 * (a0 * b2) + W3 * (a0 * b3) + W4 * (a0 * b4) + W5 * (a0 * b5)) + W * ((a1 * b0) + W * (a1 * b1) + W2 * (a1 * b2) + W3 * (a1 * b3) + W4 * (a1 * b4) + W5 * (a1 * b5)) + W2 * ((a2 * b0) + W * (a2 * b1) + W2 * (a2 * b2) + W3 * (a2 * b3) + W4 * (a2 * b4) + W5 * (a2 * b5)) + W3 * ((a3 * b0) + W * (a3 * b1) + W2 * (a3 * b2) + W3 * (a3 * b3) + W4 * (a3 * b4) + W5 * (a3 * b5)) + W4 * ((a4 * b0) + W * (a4 * b1) + W2 * (a4 * b2) + W3 * (a4 * b3) + W4 * (a4 * b4) + W5 * (a4 * b5)) + W5 * ((a5 * b0) + W * (a5 * b1) + W2 * (a5 * b2) + W3 * (a5 * b3) + W4 * (a5 * b4) + W5 * (a5 * b5)) := by
    ring
  rw [key]
  omega

end K384.Limbs
