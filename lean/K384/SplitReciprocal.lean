import K384.TwistOptimalB7
import Mathlib.Tactic.NormNum

/-! The GLV split as the Go implementation computes it for y² = x³ + 7 over
p = 2^384 - 225114369. The exact division by n is replaced by a multiplication
with a precomputed 576-bit reciprocal and a rounding shift, as in `splitLambda`
and `mulShift576` in `ecmult.go`. The theorems below show that the two halves
still reconstruct the scalar and still fit in 192 magnitude bits. -/
namespace K384.SplitReciprocal
open K384.TwistOptimalB7

set_option exponentiation.threshold 600

/-- The constant `endoNegAy`, which is the negated second coordinate of A. -/
def negAy : ℤ := 0x706e83756048d046513ee92df4188392689ec0fea9efbffd
/-- The constant `endoG1`. -/
def g1 : ℤ := 0x124f9d65e2c965c89a6edff7b53adb320992dca36a1ab5d471dea021d9bcb899e0209e3a8e9b2e219d7f02eccd22ad27f
/-- The constant `endoG2`. -/
def g2 : ℤ := 0x706e83756048d046513ee92df4188392689ec0fea9efbffdcff6ac6f097674c092697aa13adf9d13033b6603e77d3bd8

theorem negAy_eq : negAy = -ay := by decide

/-- The multiplier `endoG1` is 2^576 * By / n rounded to the nearest integer. -/
theorem g1_eq : g1 = (2^576 * byCoord + n / 2) / n := by decide

/-- The multiplier `endoG2` is 2^576 * (-Ay) / n rounded to the nearest integer. -/
theorem g2_eq : g2 = (2^576 * negAy + n / 2) / n := by decide

/-- The function `mulShift576`: the product k * g shifted right by 576 bits,
rounded by adding bit 575. -/
def mulShift576 (k g : ℤ) : ℤ := (k * g + 2^575) / 2^576

/-- The rounded quotient u of `splitLambda`. -/
def c₁ (k : ℤ) : ℤ := mulShift576 k g1
/-- The rounded quotient v of `splitLambda`. -/
def c₂ (k : ℤ) : ℤ := mulShift576 k g2

/-- The second half as an integer, before any reduction modulo n. -/
def z₂ (k : ℤ) : ℤ := c₁ k * negAy - c₂ k * byCoord
/-- The first half as an integer, obtained by subtracting the lattice vector
u * A + v * B from (k, 0). -/
def z₁ (k : ℤ) : ℤ := k - c₁ k * ax - c₂ k * bx

/-- The scalar k2 that `splitLambda` computes modulo n before the sign fix. -/
def r₂ (k : ℤ) : ℤ := (c₁ k * negAy - c₂ k * byCoord) % n
/-- The scalar k1 that `splitLambda` computes modulo n before the sign fix. -/
def r₁ (k : ℤ) : ℤ := (k - r₂ k * lam) % n

/-- The predicate `Scalar.IsHigh`. -/
def isHigh (x : ℤ) : Prop := (n - 1) / 2 < x
instance (x : ℤ) : Decidable (isHigh x) := by unfold isHigh; infer_instance

/-- The magnitude that `splitLambda` returns for a reduced scalar. -/
def mag (x : ℤ) : ℤ := if isHigh x then n - x else x
/-- The signed value that the returned magnitude and sign flag denote. -/
def signed (x : ℤ) : ℤ := if isHigh x then -mag x else mag x

/-- The integer halves reconstruct every integer scalar modulo n. -/
theorem reconstruct_int (k : ℤ) : z₁ k + lam * z₂ k ≡ k [ZMOD n] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨c₁ k * ((ax + lam * ay) / n) + c₂ k * ((bx + lam * byCoord) / n), ?_⟩
  obtain ⟨a, b⟩ := lattice_kernel
  have ha := Int.emod_add_mul_ediv (ax + lam * ay) n
  have hb := Int.emod_add_mul_ediv (bx + lam * byCoord) n
  rw [a, zero_add] at ha
  rw [b, zero_add] at hb
  unfold z₁ z₂
  rw [negAy_eq]
  linear_combination -(c₁ k) * ha - (c₂ k) * hb

private theorem shift_bounds (k g : ℤ) :
    0 ≤ k * g + 2^575 - mulShift576 k g * 2^576 ∧
    k * g + 2^575 - mulShift576 k g * 2^576 < 2^576 := by
  have h := Int.emod_add_mul_ediv (k * g + 2^575) (2^576)
  have h₀ := Int.emod_nonneg (k * g + 2^575) (by norm_num : (2^576 : ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos (k * g + 2^575) (by norm_num : (0 : ℤ) < 2^576)
  unfold mulShift576
  rw [mul_comm (2^576 : ℤ)] at h
  constructor <;> linarith

/-- For every reduced scalar, both integer halves fit in 192 magnitude bits. -/
theorem split_bounds_int (k : ℤ) (h₀ : 0 ≤ k) (h₁ : k < n) :
    |z₁ k| < 2^192 ∧ |z₂ k| < 2^192 := by
  obtain ⟨hulo, huhi⟩ := shift_bounds k g1
  obtain ⟨hvlo, hvhi⟩ := shift_bounds k g2
  change _ ≤ _ - c₁ k * _ at hulo
  change _ - c₁ k * _ < _ at huhi
  change _ ≤ _ - c₂ k * _ at hvlo
  change _ - c₂ k * _ < _ at hvhi
  simp only [abs_lt, z₁, z₂]
  unfold n at h₁
  unfold g1 at hulo huhi
  unfold g2 at hvlo hvhi
  unfold negAy ax bx byCoord
  norm_num1 at *
  constructor <;> constructor <;> linarith only [h₀, h₁, hulo, huhi, hvlo, hvhi]

private theorem signed_emod (y : ℤ) (h : |y| < 2^192) : signed (y % n) = y := by
  rw [abs_lt] at h
  unfold signed mag isHigh n
  norm_num1 at h ⊢
  split_ifs <;> omega

private theorem mag_emod (y : ℤ) (h : |y| < 2^192) : mag (y % n) = |y| := by
  rw [abs_lt] at h
  unfold mag isHigh n
  norm_num1 at h ⊢
  rcases abs_cases y with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> split_ifs <;> omega

private theorem r₂_eq (k : ℤ) : r₂ k = z₂ k % n := rfl

private theorem r₁_eq (k : ℤ) : r₁ k = z₁ k % n := by
  have h : k - r₂ k * lam ≡ z₁ k [ZMOD n] := by
    have h₁ : r₂ k ≡ z₂ k [ZMOD n] := by rw [r₂_eq]; exact Int.mod_modEq _ _
    have h₂ := reconstruct_int k
    calc k - r₂ k * lam ≡ k - z₂ k * lam [ZMOD n] := (Int.ModEq.refl k).sub (h₁.mul_right lam)
      _ ≡ (z₁ k + lam * z₂ k) - z₂ k * lam [ZMOD n] := (h₂.symm).sub_right _
      _ = z₁ k := by ring
  exact h

/-- The signed values that `splitLambda` returns are the integer halves. -/
theorem signed_eq (k : ℤ) (h₀ : 0 ≤ k) (h₁ : k < n) :
    signed (r₁ k) = z₁ k ∧ signed (r₂ k) = z₂ k := by
  obtain ⟨a, b⟩ := split_bounds_int k h₀ h₁
  rw [r₁_eq, r₂_eq]
  exact ⟨signed_emod _ a, signed_emod _ b⟩

/-- The main statement about `splitLambda`. For every reduced scalar k, both
returned magnitudes are below 2^192, and the signed halves they denote satisfy
k1 + lambda * k2 ≡ k modulo n. -/
theorem split_lambda (k : ℤ) (h₀ : 0 ≤ k) (h₁ : k < n) :
    mag (r₁ k) < 2^192 ∧ mag (r₂ k) < 2^192 ∧
    signed (r₁ k) + lam * signed (r₂ k) ≡ k [ZMOD n] := by
  obtain ⟨a, b⟩ := split_bounds_int k h₀ h₁
  obtain ⟨s₁, s₂⟩ := signed_eq k h₀ h₁
  refine ⟨?_, ?_, ?_⟩
  · rw [r₁_eq, mag_emod _ a]; exact a
  · rw [r₂_eq, mag_emod _ b]; exact b
  · rw [s₁, s₂]; exact reconstruct_int k

end K384.SplitReciprocal
