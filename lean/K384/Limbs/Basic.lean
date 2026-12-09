import K384.Limbs.Gen
import Mathlib.Tactic

/-! Shared definitions for the proofs about the extracted limb code: the value
of a little-endian limb tuple, the predicate that every limb is a machine word,
and the facts about the bitwise operations that `omega` cannot see through. -/
namespace K384.Limbs

/-- 2^64, the number of values of a machine word. The notations expand to
numerals, which is the form `omega` needs. -/
scoped notation "W" => (18446744073709551616 : ℕ)
scoped notation "W2" => (340282366920938463463374607431768211456 : ℕ)
scoped notation "W3" => (6277101735386680763835789423207666416102355444464034512896 : ℕ)
scoped notation "W4" =>
  (115792089237316195423570985008687907853269984665640564039457584007913129639936 : ℕ)
scoped notation "W5" =>
  (2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576 : ℕ)
/-- 2^384. -/
scoped notation "W6" =>
  (39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306816 : ℕ)

abbrev T6 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev T12 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The integer that six little-endian limbs stand for. -/
def val6 (t : T6) : ℕ :=
  t.1 + W * t.2.1 + W2 * t.2.2.1 + W3 * t.2.2.2.1 + W4 * t.2.2.2.2.1 + W5 * t.2.2.2.2.2

/-- Every one of six limbs is a machine word. -/
def lt6 (t : T6) : Prop :=
  t.1 < W ∧ t.2.1 < W ∧ t.2.2.1 < W ∧ t.2.2.2.1 < W ∧ t.2.2.2.2.1 < W ∧ t.2.2.2.2.2 < W

/-- The integer that twelve little-endian limbs stand for. -/
def val12 (t : T12) : ℕ :=
  val6 (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1) +
    W6 * val6 t.2.2.2.2.2.2

/-- Every one of twelve limbs is a machine word. -/
def lt12 (t : T12) : Prop :=
  lt6 (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1) ∧ lt6 t.2.2.2.2.2.2

theorem val6_lt {t : T6} (h : lt6 t) : val6 t < W6 := by
  simp only [lt6, val6] at *
  omega

theorem mul_le {x y : ℕ} (hx : x < W) (hy : y < W) :
    x * y ≤ 340282366920938463426481119284349108225 := by
  have := Nat.mul_le_mul (Nat.le_of_lt_succ hx) (Nat.le_of_lt_succ hy)
  simpa using this

/-- Doubling across two words: the shifted word and the bit carried in from the
word below occupy different bits, so the `|` of the Go code is an addition. -/
theorem lor_shl_shr {x y : ℕ} (hy : y < W) :
    lor (shl x 1) (shr y 63) = shl x 1 + shr y 63 := by
  have h1 : shl x 1 = (x % 9223372036854775808) <<< 1 := by
    simp only [shl, Nat.shiftLeft_eq]
    omega
  have h2 : shr y 63 < 2 ^ 1 := by
    simp only [shr]
    omega
  rw [lor, h1, Nat.shiftLeft_add_eq_or_of_lt h2]

/-- A left shift by one and the bit it pushes out. -/
theorem shl_shr (x : ℕ) : shl x 1 + W * shr x 63 = 2 * x := by
  simp only [shl, shr]
  omega

/-- The masked select `x ^ (-c & (x ^ y))` of the Go code picks `y` when the
bit `c` is set and `x` otherwise. -/
theorem select {x y c : ℕ} (hx : x < W) (hy : y < W) (hc : c ≤ 1) :
    lxor x (land (wneg c) (lxor x y)) = if c = 1 then y else x := by
  have hxy : x ^^^ y < 2 ^ 64 := Nat.xor_lt_two_pow (by simpa using hx) (by simpa using hy)
  interval_cases c
  · simp [lxor, land, wneg]
  · have : wneg 1 = 2 ^ 64 - 1 := by simp [wneg]
    simp only [lxor, land, this, if_true]
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hxy, ← Nat.xor_assoc,
      Nat.xor_self, Nat.zero_xor]

/-- The `|` of two bits. -/
theorem lor_bit {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    lor a b = if a = 0 ∧ b = 0 then 0 else 1 := by
  interval_cases a <;> interval_cases b <;> simp [lor]

/-- `(x | -x) >> 63` is the bit that says whether the word `x` is nonzero. -/
theorem nonzero_bit {x : ℕ} (hx : x < W) :
    shr (lor x (wneg x)) 63 = if x = 0 then 0 else 1 := by
  by_cases h0 : x = 0
  · simp [h0, shr, lor, wneg]
  · have hn : wneg x = W - x := by
      simp only [wneg]
      omega
    have hlt : x ||| (W - x) < 2 ^ 64 :=
      Nat.or_lt_two_pow (by simpa using hx) (by omega)
    have h1 : x ≤ x ||| (W - x) := Nat.left_le_or
    have h2 : W - x ≤ x ||| (W - x) := Nat.right_le_or
    simp only [shr, lor, hn, h0, if_false]
    omega

/-- The `|` of two words is zero exactly when both are, and it is a word. -/
theorem lor_word {x y : ℕ} (hx : x < W) (hy : y < W) :
    lor x y < W ∧ (lor x y = 0 ↔ x = 0 ∧ y = 0) := by
  refine ⟨Nat.or_lt_two_pow (n := 64) (by simpa using hx) (by simpa using hy), ?_⟩
  have h1 : x ≤ x ||| y := Nat.left_le_or
  have h2 : y ≤ x ||| y := Nat.right_le_or
  constructor
  · intro h
    simp only [lor] at h
    omega
  · rintro ⟨rfl, rfl⟩
    simp [lor]

/-- The masked copy `x & -c` of the Go code keeps `x` when the bit `c` is set
and gives zero otherwise. -/
theorem keep {x c : ℕ} (hx : x < W) (hc : c ≤ 1) :
    land x (wneg c) = if c = 1 then x else 0 := by
  interval_cases c
  · simp [land, wneg]
  · have : wneg 1 = 2 ^ 64 - 1 := by simp [wneg]
    simp only [land, this, if_true]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by simpa using hx)]

/-! The facts that `limb_facts` derives from the equations of the bindings. -/

theorem addLo_lt' {x a b c : ℕ} (h : x = addLo a b c) : x < W := by
  subst h
  simp only [addLo]
  omega

theorem add_pair {lo cy a b c : ℕ} (h1 : lo = addLo a b c) (h2 : cy = addCy a b c) :
    lo + W * cy = a + b + c := by
  subst h1 h2
  simp only [addLo, addCy]
  omega

theorem addCy_le' {cy a b c : ℕ} (h : cy = addCy a b c) (ha : a < W) (hb : b < W)
    (hc : c ≤ 1) : cy ≤ 1 := by
  subst h
  simp only [addCy]
  omega

theorem mulLo_lt' {x a b : ℕ} (h : x = mulLo a b) : x < W := by
  subst h
  simp only [mulLo]
  omega

theorem mul_pair {hi lo a b : ℕ} (h1 : hi = mulHi a b) (h2 : lo = mulLo a b) :
    lo + W * hi = a * b := by
  subst h1 h2
  simp only [mulHi, mulLo]
  omega

theorem mulHi_lt' {hi a b : ℕ} (h : hi = mulHi a b) (ha : a < W) (hb : b < W) : hi < W := by
  subst h
  have := mul_le ha hb
  simp only [mulHi]
  omega

/-- One `bits.Sub64`: the difference word and the borrow. -/
theorem sub_step {x y b d w : ℕ} (hd : d = subLo x y b) (hw : w = subBw x y b)
    (hx : x < W) (hy : y < W) (hb : b ≤ 1) : d + y + b = x + W * w ∧ d < W ∧ w ≤ 1 := by
  subst hd hw
  simp only [subLo, subBw]
  split <;> omega

end K384.Limbs

namespace K384.Limbs.Tactic
open Lean Elab Tactic Meta

/-- Remove the equations `hx*` that `let_intros` produced and the equations
`ex*` that `limb_facts` derived from them, which leaves the bounds. -/
elab "clear_eqs" : tactic => do
  let g ← getMainGoal
  let fvars := (← g.getDecl).lctx.foldl (init := #[]) fun acc d =>
    let n := d.userName.toString
    if n.startsWith "hx" || n.startsWith "ex" then acc.push d.fvarId else acc
  replaceMainGoal [← g.tryClearMany fvars]

/-- Close a side condition of `limb_facts`: a bound that is in the context or
follows from the bounds there. -/
macro "limb_side" : tactic => `(tactic| first | assumption | (clear_eqs; omega))

/-- Replace the equations of `bits.Add64`, `bits.Mul64` and `bits.Sub64`
bindings by what they say about natural numbers. For the two results of one
call this is a single linear equation, such as `lo + 2^64 * carry = a + b + c`,
together with bounds such as `lo < 2^64` and `carry ≤ 1`. The equations are named
`ex*` and the bounds `bx*`. A bound whose side conditions can't be found from
the bounds already in the context is skipped. Other bindings are left alone.

`omega` could derive all of this from the definitions, but it is far faster
when it is handed the facts. -/
elab "limb_facts" : tactic => withMainContext do
  let lctx ← getLCtx
  let mut prev : Option (Name × Name × Array Expr) := none
  let mut done : Array Name := #[]
  let mut steps : Array (TSyntax `tactic) := #[]
  for d in lctx do
    let n := d.userName
    let s := n.toString
    unless s.startsWith "hx" do continue
    let some (_, _, rhs) := (← instantiateMVars d.type).eq? | continue
    let .const op _ := rhs.getAppFn | continue
    let args := rhs.getAppArgs
    let h := mkIdent n
    let k := s.drop 2
    let ex := mkIdent (Name.mkSimple ("ex" ++ k))
    let bx := mkIdent (Name.mkSimple ("bx" ++ k))
    let paired := match prev with
      | some (_, _, a) => a == args
      | none => false
    match op, prev with
    | ``addLo, _ =>
      steps := steps.push (← `(tactic| have $bx := addLo_lt' $h))
      prev := some (``addLo, n, args)
    | ``addCy, some (``addLo, p, _) =>
      if paired then
        steps := steps.push (← `(tactic| have $ex := add_pair $(mkIdent p) $h))
        steps := steps.push
          (← `(tactic| try have $bx := addCy_le' $h (by limb_side) (by limb_side) (by limb_side)))
        done := done.push p |>.push n
      prev := none
    | ``mulHi, _ => prev := some (``mulHi, n, args)
    | ``mulLo, some (``mulHi, p, _) =>
      steps := steps.push (← `(tactic| have $bx := mulLo_lt' $h))
      if paired then
        steps := steps.push (← `(tactic| have $ex := mul_pair $(mkIdent p) $h))
        let bh := mkIdent (Name.mkSimple ("bx" ++ p.toString.drop 2))
        steps := steps.push
          (← `(tactic| try have $bh := mulHi_lt' $(mkIdent p) (by limb_side) (by limb_side)))
        done := done.push p |>.push n
      prev := none
    | ``subLo, _ => prev := some (``subLo, n, args)
    | ``subBw, some (``subLo, p, _) =>
      if paired then
        steps := steps.push
          (← `(tactic| have $ex := sub_step $(mkIdent p) $h (by limb_side) (by limb_side) (by limb_side)))
        done := done.push p |>.push n
      prev := none
    | _, _ => prev := none
  for t in steps do
    evalTactic t
  for n in done do
    evalTactic (← `(tactic| clear $(mkIdent n)))

/-- `have_hx r := lemma a n args` is `have r := lemma hxa ... hx(a+n-1) args`:
it applies a lemma to the `n` equations that `let_intros` produced for the
bindings numbered from `a`. -/
elab "have_hx " r:ident " := " f:ident a:num n:num args:(colGt term:max)* : tactic => do
  let hs : Array Term := (Array.range n.getNat).map fun i =>
    (mkIdent (Name.mkSimple s!"hx{a.getNat + i}") : Term)
  evalTactic (← `(tactic| have $r := $f $hs* $args*))

/-- Remove the equations that `let_intros` produced. -/
elab "clear_hx" : tactic => do
  let g ← getMainGoal
  let fvars := (← g.getDecl).lctx.foldl (init := #[]) fun acc d =>
    if d.userName.toString.startsWith "hx" then acc.push d.fvarId else acc
  replaceMainGoal [← g.tryClearMany fvars]

end K384.Limbs.Tactic
