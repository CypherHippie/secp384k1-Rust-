import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination

/-! Addition chains on y² = x³ + b that are checked with integer arithmetic
modulo N and then interpreted in the group of the curve over 𝔽ᵣ for any prime
r dividing N. Each step supplies its slope and the inverse of the slope's
denominator, so no step needs a modular inversion or a case split. Taking
r = N gives scalar multiples on a curve over a prime field. Taking a proper
divisor r of N is what an elliptic curve primality proof needs. -/
namespace K384.Chain
open WeierstrassCurve.Affine

/-- The curve y² = x³ + b over the integers modulo r. -/
def short (r : ℕ) (b : ℤ) : WeierstrassCurve.Affine (ZMod r) := ⟨0, 0, 0, 0, (b : ZMod r)⟩

/-- A checked addition chain. `Reach N b gx gy k x y` says that a sequence of
doublings and additions of the base point (gx, gy), each verified modulo N,
leads from the base point to (x, y) and that the matching scalar is k. -/
inductive Reach (N b gx gy : ℤ) : ℕ → ℤ → ℤ → Prop where
  | start : Reach N b gx gy 1 gx gy
  | double (k : ℕ) {x y : ℤ} (X Y m w : ℤ) : Reach N b gx gy k x y →
      (2 * y * w - 1) % N = 0 → (3 * x ^ 2 - m * (2 * y)) % N = 0 →
      (m ^ 2 - 2 * x - X) % N = 0 → (m * (x - X) - y - Y) % N = 0 →
      Reach N b gx gy (2 * k) X Y
  | succ (k : ℕ) {x y : ℤ} (X Y m w : ℤ) : Reach N b gx gy k x y →
      ((x - gx) * w - 1) % N = 0 → (y - gy - m * (x - gx)) % N = 0 →
      (m ^ 2 - x - gx - X) % N = 0 → (m * (x - X) - y - Y) % N = 0 →
      Reach N b gx gy (k + 1) X Y

variable {r : ℕ} [Fact r.Prime] {N b gx gy : ℤ}

theorem equation {x y : ZMod r} : (short r b).Equation x y ↔ y ^ 2 = x ^ 3 + b := by
  simp [WeierstrassCurve.Affine.equation_iff, short]

/-- Every affine solution is a nonsingular point when 6b is invertible. -/
theorem nonsingular (h6 : ((6 * b : ℤ) : ZMod r) ≠ 0) {x y : ZMod r}
    (h : y ^ 2 = x ^ 3 + b) : (short r b).Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨equation.mpr h, ?_⟩
  by_contra hc
  simp only [short, zero_mul, mul_zero, add_zero, sub_zero, not_or, not_not] at hc
  obtain ⟨hx, hy⟩ := hc
  apply h6
  push_cast
  linear_combination 3 * y * hy + 2 * x * hx - 6 * h

/-- A congruence modulo N holds in the integers modulo any divisor of N. -/
theorem cast_eq_zero {e : ℤ} (hr : (r : ℤ) ∣ N) (h : e % N = 0) : ((e : ℤ) : ZMod r) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd e r).mpr (hr.trans (Int.dvd_of_emod_eq_zero h))

/-- The base point of a chain as a point of the curve over 𝔽ᵣ. -/
def gen (h6 : ((6 * b : ℤ) : ZMod r) ≠ 0) (hr : (r : ℤ) ∣ N)
    (hg : (gy ^ 2 - (gx ^ 3 + b)) % N = 0) : (short r b).Point :=
  .some (nonsingular h6 (x := gx) (y := gy) (by
    have := cast_eq_zero hr hg
    push_cast at this
    linear_combination this))

theorem gen_ne_zero (h6 : ((6 * b : ℤ) : ZMod r) ≠ 0) (hr : (r : ℤ) ∣ N)
    (hg : (gy ^ 2 - (gx ^ 3 + b)) % N = 0) : gen h6 hr hg ≠ 0 :=
  Point.some_ne_zero _

omit [Fact r.Prime] in
private theorem exists_some {W : WeierstrassCurve.Affine (ZMod r)} {x y X Y : ZMod r}
    (h : W.Nonsingular x y) (hx : x = X) (hy : y = Y) :
    ∃ h' : W.Nonsingular X Y, Point.some h = Point.some h' := by
  subst hx; subst hy; exact ⟨h, rfl⟩

private theorem negY_eq (x y : ZMod r) : (short r b).negY x y = -y := by
  simp [negY, short]

/-- A checked chain computes the scalar multiple it claims over 𝔽ᵣ. -/
theorem Reach.sound (h6 : ((6 * b : ℤ) : ZMod r) ≠ 0) (hr : (r : ℤ) ∣ N)
    (hg : (gy ^ 2 - (gx ^ 3 + b)) % N = 0) {k : ℕ} {x y : ℤ}
    (h : Reach N b gx gy k x y) :
    ∃ hxy : (short r b).Nonsingular (x : ZMod r) (y : ZMod r),
      k • gen h6 hr hg = Point.some hxy := by
  induction h with
  | start => exact ⟨_, one_nsmul _⟩
  | @double k x y X Y m w _ e₁ e₂ e₃ e₄ ih =>
    obtain ⟨hxy, ih⟩ := ih
    have e₁ := cast_eq_zero hr e₁
    have e₂ := cast_eq_zero hr e₂
    have e₃ := cast_eq_zero hr e₃
    have e₄ := cast_eq_zero hr e₄
    push_cast at e₁ e₂ e₃ e₄
    have hn : (y : ZMod r) ≠ (short r b).negY x y := by
      rw [negY_eq]
      intro hc
      have : (1 : ZMod r) = 0 := by linear_combination (w : ZMod r) * hc - e₁
      exact one_ne_zero this
    have hs : (short r b).slope x x y y = m := by
      rw [slope_of_Y_ne rfl hn, negY_eq]
      have hd : (y : ZMod r) - -y ≠ 0 := sub_ne_zero.mpr (by rwa [negY_eq] at hn)
      rw [div_eq_iff hd]
      simp only [short]
      linear_combination e₂
    rw [two_mul, add_nsmul, ih, Point.add_some (fun hc => hn hc.2)]
    apply exists_some
    · rw [hs]
      simp only [addX, short]
      linear_combination e₃
    · rw [hs]
      simp only [addY, negAddY, addX, negY, short]
      linear_combination e₄ - (m : ZMod r) * e₃
  | @succ k x y X Y m w _ e₁ e₂ e₃ e₄ ih =>
    obtain ⟨hxy, ih⟩ := ih
    have e₁ := cast_eq_zero hr e₁
    have e₂ := cast_eq_zero hr e₂
    have e₃ := cast_eq_zero hr e₃
    have e₄ := cast_eq_zero hr e₄
    push_cast at e₁ e₂ e₃ e₄
    have hn : (x : ZMod r) ≠ gx := by
      intro hc
      have : (1 : ZMod r) = 0 := by linear_combination (w : ZMod r) * hc - e₁
      exact one_ne_zero this
    have hs : (short r b).slope x gx y gy = m := by
      rw [slope_of_X_ne hn, div_eq_iff (sub_ne_zero.mpr hn)]
      linear_combination e₂
    rw [succ_nsmul, ih, gen, Point.add_some (fun hc => hn hc.1)]
    apply exists_some
    · rw [hs]
      simp only [addX, short]
      linear_combination e₃
    · rw [hs]
      simp only [addY, negAddY, addX, negY, short]
      linear_combination e₄ - (m : ZMod r) * e₃

/-- A chain that ends at the negation of the base point shows that the next
multiple is zero. -/
theorem Reach.closes (h6 : ((6 * b : ℤ) : ZMod r) ≠ 0) (hr : (r : ℤ) ∣ N)
    (hg : (gy ^ 2 - (gx ^ 3 + b)) % N = 0) {k : ℕ} {x y : ℤ}
    (h : Reach N b gx gy k x y) (hx : (x - gx) % N = 0) (hy : (y + gy) % N = 0) :
    (k + 1) • gen h6 hr hg = 0 := by
  obtain ⟨hxy, ih⟩ := h.sound h6 hr hg
  have hx := cast_eq_zero hr hx
  have hy := cast_eq_zero hr hy
  push_cast at hx hy
  rw [succ_nsmul, ih, gen]
  refine Point.add_of_Y_eq (by linear_combination hx) ?_
  rw [negY_eq]
  linear_combination hy

end K384.Chain
