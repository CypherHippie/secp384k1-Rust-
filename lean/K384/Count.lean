import K384.Chain
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-! Point counts for y² = x³ + b over 𝔽ᵣ in terms of the quadratic character.
Each x contributes one more point than the character of x³ + b. When -1 is a
non-residue, the curve and its twist y² = x³ - b therefore have 2r + 2 points
in total. The same formula gives the elementary bound of 2r + 1 points. -/
namespace K384.Chain
open WeierstrassCurve.Affine

variable {r : ℕ} [Fact r.Prime] {b : ℤ}

/-- A point is either the point at infinity or an affine solution. -/
def pointEquiv (h6 : ((6 * b : ℤ) : ZMod r) ≠ 0) :
    (short r b).Point ≃ Option {xy : ZMod r × ZMod r // xy.2 ^ 2 = xy.1 ^ 3 + b} where
  toFun P := match P with
    | .zero => none
    | .some (x := x) (y := y) h => some ⟨(x, y), equation.mp h.1⟩
  invFun o := match o with
    | none => .zero
    | some ⟨(_, _), h⟩ => .some (nonsingular h6 h)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨⟨x, y⟩, h⟩) <;> rfl

theorem finite_point (h6 : ((6 * b : ℤ) : ZMod r) ≠ 0) : Finite (short r b).Point :=
  Finite.of_equiv _ (pointEquiv h6).symm

theorem ringChar_ne_two (h6 : ((6 * b : ℤ) : ZMod r) ≠ 0) : ringChar (ZMod r) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  intro h2
  apply h6
  have h : ((2 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff 2 r).mpr (h2 ▸ dvd_rfl)
  push_cast at h ⊢
  linear_combination 3 * (b : ZMod r) * h

/-- The number of points, with one term for each x-coordinate. -/
theorem card_point (h6 : ((6 * b : ℤ) : ZMod r) ≠ 0) :
    (Nat.card (short r b).Point : ℤ) =
      1 + ∑ x : ZMod r, (quadraticChar (ZMod r) (x ^ 3 + b) + 1) := by
  rw [Nat.card_congr (pointEquiv h6), Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  push_cast
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← quadraticChar_card_sqrts (ringChar_ne_two h6) (x ^ 3 + b), ← Finset.natCast_card_filter]
  congr 2
  ext y
  simp

/-- The curve and its twist by -1 together have 2r + 2 points. -/
theorem card_add_card_neg (h6 : ((6 * b : ℤ) : ZMod r) ≠ 0) (h4 : r % 4 = 3) :
    Nat.card (short r b).Point + Nat.card (short r (-b)).Point = 2 * r + 2 := by
  have h6' : ((6 * -b : ℤ) : ZMod r) ≠ 0 := by
    intro hc; apply h6; push_cast at hc ⊢; linear_combination -hc
  have hneg : quadraticChar (ZMod r) (-1) = -1 := by
    rw [quadraticChar_neg_one (ringChar_ne_two h6), ZMod.card, ZMod.χ₄_nat_three_mod_four h4]
  have key : (Nat.card (short r b).Point : ℤ) + Nat.card (short r (-b)).Point = 2 * r + 2 := by
    rw [card_point h6, card_point h6', ← Equiv.sum_comp (Equiv.neg (ZMod r))
      (fun x => quadraticChar (ZMod r) (x ^ 3 + ((-b : ℤ) : ZMod r)) + 1)]
    have : ∀ x : ZMod r, quadraticChar (ZMod r) ((Equiv.neg (ZMod r)) x ^ 3 + ((-b : ℤ) : ZMod r)) + 1
        = 2 - (quadraticChar (ZMod r) (x ^ 3 + b) + 1) := by
      intro x
      have : (Equiv.neg (ZMod r)) x ^ 3 + ((-b : ℤ) : ZMod r) = -1 * (x ^ 3 + b) := by
        simp only [Equiv.neg_apply]; push_cast; ring
      rw [this, map_mul, hneg]
      ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    ring
  exact_mod_cast key

/-- No x-coordinate carries more than two points. -/
theorem card_point_le (h6 : ((6 * b : ℤ) : ZMod r) ≠ 0) :
    Nat.card (short r b).Point ≤ 2 * r + 1 := by
  have key : (Nat.card (short r b).Point : ℤ) ≤ 2 * r + 1 := by
    rw [card_point h6]
    have : ∑ x : ZMod r, (quadraticChar (ZMod r) (x ^ 3 + b) + 1) ≤ ∑ _x : ZMod r, (2 : ℤ) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rcases quadraticChar_isQuadratic (ZMod r) (x ^ 3 + b) with h | h | h <;> rw [h] <;> norm_num
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at this
    linarith
  exact_mod_cast key

end K384.Chain
