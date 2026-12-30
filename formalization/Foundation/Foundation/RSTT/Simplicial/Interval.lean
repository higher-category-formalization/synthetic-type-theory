import Foundation.RSTT.Tope.Syntax

/-!
# The strict interval

RS v5, §3.1, pp. 12–13. The signature supplies the interval, two endpoints
and the order symbol. The seven sequents below specify the extra inference
rules of the theory. Each variable belongs to the interval, with slots 0, 1,
2 for x, y, z respectively. This convention indexes the variables of a
schema, independently of any order in which its instances are constructed.
-/
namespace RSTT.Simplicial

inductive Endpt where
  | zero
  | one
  deriving DecidableEq, Repr

abbrev sig : Signature where
  Atom := Unit
  Const := Endpt
  Rel := Unit
  sort _ := ()
  domain _ := ()

abbrev interval : Cube sig := .atom ()

variable {n : Nat} {Ξ : CubeCtx sig n}

abbrev zero : Point sig n := .const Endpt.zero
abbrev one : Point sig n := .const Endpt.one
abbrev le (x y : Point sig n) : Tope sig n := .rel () x y

@[simp] theorem typedZero : Typed Ξ zero interval :=
  Typed.const (Ξ := Ξ) Endpt.zero

@[simp] theorem typedOne : Typed Ξ one interval :=
  Typed.const (Ξ := Ξ) Endpt.one

theorem leForm {x y : Point sig n} (hx : Typed Ξ x interval) (hy : Typed Ξ y interval) :
    Form Ξ (le x y) :=
  Form.rel (Ξ := Ξ) () hx hy

inductive Rule where
  | refl
  | trans
  | antisymm
  | total
  | lower
  | upper
  | distinct
  deriving DecidableEq, Repr

/-- A context of independent interval variables. -/
abbrev intervalCtx (n : Nat) : CubeCtx sig n := fun _ => interval

theorem typedVar (i : Fin n) : Typed (intervalCtx n) (.var i) interval :=
  Typed.var i

/-- The law corresponding to each displayed sequent in RS §3.1. In
particular, totality is a disjunctive cover, with no disjointness claim. -/
def Rule.law : Rule → Law sig
  | .refl =>
    { arity := 1
      ctx := intervalCtx 1
      premises := []
      conclusion := le (.var 0) (.var 0)
      inputs := WF.nil
      output := leForm (typedVar 0) (typedVar 0) }
  | .trans =>
    { arity := 3
      ctx := intervalCtx 3
      premises := [le (.var 0) (.var 1), le (.var 1) (.var 2)]
      conclusion := le (.var 0) (.var 2)
      inputs := (WF.single (leForm (typedVar 1) (typedVar 2))).cons
        (leForm (typedVar 0) (typedVar 1))
      output := leForm (typedVar 0) (typedVar 2) }
  | .antisymm =>
    { arity := 2
      ctx := intervalCtx 2
      premises := [le (.var 0) (.var 1), le (.var 1) (.var 0)]
      conclusion := .eq (.var 0) (.var 1)
      inputs := (WF.single (leForm (typedVar 1) (typedVar 0))).cons
        (leForm (typedVar 0) (typedVar 1))
      output := .eq (typedVar 0) (typedVar 1) }
  | .total =>
    { arity := 2
      ctx := intervalCtx 2
      premises := []
      conclusion := .disj (le (.var 0) (.var 1)) (le (.var 1) (.var 0))
      inputs := WF.nil
      output := .disj (leForm (typedVar 0) (typedVar 1)) (leForm (typedVar 1) (typedVar 0)) }
  | .lower =>
    { arity := 1
      ctx := intervalCtx 1
      premises := []
      conclusion := le zero (.var 0)
      inputs := WF.nil
      output := leForm typedZero (typedVar 0) }
  | .upper =>
    { arity := 1
      ctx := intervalCtx 1
      premises := []
      conclusion := le (.var 0) one
      inputs := WF.nil
      output := leForm (typedVar 0) typedOne }
  | .distinct =>
    { arity := 0
      ctx := intervalCtx 0
      premises := [.eq zero one]
      conclusion := .bot
      inputs := WF.single (.eq typedZero typedOne)
      output := .bot }

abbrev theory : Theory sig := ⟨Rule, Rule.law⟩

end RSTT.Simplicial
