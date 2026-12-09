import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The 64-bit operations that the Go limb code uses, as functions on natural
numbers. A machine word is a natural number below 2^64, and each definition
states the result of the Go operation on such words.

`mulHi` and `mulLo` are the two results of `bits.Mul64`, `addLo` and `addCy`
those of `bits.Add64`, `subLo` and `subBw` those of `bits.Sub64`. The `w`
operations are Go's wrapping `+`, `-`, `*` and unary `-` on `uint64`, and the
rest are the shifts and the bitwise operators. -/
namespace K384.Limbs

/-- The high word of the 128-bit product. -/
def mulHi (x y : ℕ) : ℕ := x * y / 18446744073709551616
/-- The low word of the 128-bit product. -/
def mulLo (x y : ℕ) : ℕ := x * y % 18446744073709551616

/-- The sum word of an addition with carry in. -/
def addLo (x y c : ℕ) : ℕ := (x + y + c) % 18446744073709551616
/-- The carry out of an addition with carry in. -/
def addCy (x y c : ℕ) : ℕ := (x + y + c) / 18446744073709551616

/-- The difference word of a subtraction with borrow in. -/
def subLo (x y b : ℕ) : ℕ := (x + 18446744073709551616 - (y + b)) % 18446744073709551616
/-- The borrow out of a subtraction with borrow in. -/
def subBw (x y b : ℕ) : ℕ := if x < y + b then 1 else 0

def wadd (x y : ℕ) : ℕ := (x + y) % 18446744073709551616
def wsub (x y : ℕ) : ℕ := (x + 18446744073709551616 - y) % 18446744073709551616
def wmul (x y : ℕ) : ℕ := x * y % 18446744073709551616
def wneg (x : ℕ) : ℕ := (18446744073709551616 - x) % 18446744073709551616

def shl (x k : ℕ) : ℕ := x * 2 ^ k % 18446744073709551616
def shr (x k : ℕ) : ℕ := x / 2 ^ k

def lor (x y : ℕ) : ℕ := x ||| y
def land (x y : ℕ) : ℕ := x &&& y
def lxor (x y : ℕ) : ℕ := x ^^^ y

end K384.Limbs

namespace K384.Limbs.Tactic
open Lean Elab Tactic Meta

/-- Turn a goal `let x := v; b` into `b` with `x` and `hx : x = v` in the
context, and repeat for every leading `let`. The value of `x` is forgotten, so
later steps see a variable and an equation instead of a nested term. -/
elab "let_intros" : tactic => do
  repeat
    let g ← getMainGoal
    let t ← instantiateMVars (← g.getType)
    let .letE n ty v b _ := t | break
    let g1 ← g.withContext do
      let newT ← withLocalDeclD n ty fun x => do
        mkForallFVars #[x] (← mkArrow (← mkEq x v) (b.instantiate1 x))
      let m ← mkFreshExprSyntheticOpaqueMVar newT (← g.getTag)
      g.assign (mkApp2 m v (← mkEqRefl v))
      pure m.mvarId!
    let (_, g2) ← g1.intro n
    let (_, g3) ← g2.intro (Name.mkSimple ("h" ++ n.toString))
    replaceMainGoal [g3]

end K384.Limbs.Tactic
