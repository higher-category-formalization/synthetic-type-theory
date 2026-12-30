import Foundation.RSTT.Simplicial.Interval
import Foundation.RSTT.Tope.Derivation

/-!
# Instances of the interval rules

These constructors apply the seven named laws of §3.1. Their inputs are
ordinary derivations in a common context. Each use records the instantiating
tuple of points and the proofs of the premises in the derivation tree.
-/

namespace RSTT.Simplicial

variable {n : Nat} {Ξ : CubeCtx sig n} {Φ : TopeCtx sig n} {x y z : Point sig n}

theorem leSides (h : Form Ξ (le x y)) : Typed Ξ x interval ∧ Typed Ξ y interval := by
  cases h with
  | rel _ hx hy => exact ⟨hx, hy⟩

private def two (x y : Point sig n) : PSub sig 2 n := Fin.cases x (fun _ => y)

private def three (x y z : Point sig n) : PSub sig 3 n := Fin.cases x (two y z)

private theorem typedTwo (hx : Typed Ξ x interval) (hy : Typed Ξ y interval) :
    TypedSub (intervalCtx 2) Ξ (two x y) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hx
  | succ => exact hy

private theorem typedThree (hx : Typed Ξ x interval) (hy : Typed Ξ y interval)
    (hz : Typed Ξ z interval) : TypedSub (intervalCtx 3) Ξ (three x y z) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hx
  | succ i => exact typedTwo hy hz i

def leRefl (hx : Typed Ξ x interval) : Deriv theory Ξ Φ (le x x) :=
  Deriv.rule (T := theory) (Ξ := Ξ) (Φ := Φ) Rule.refl (σ := fun _ => x) (fun _ => hx) (fun _ i => nomatch i)

def leTrans (d : Deriv theory Ξ Φ (le x y)) (e : Deriv theory Ξ Φ (le y z)) :
    Deriv theory Ξ Φ (le x z) := by
  refine Deriv.rule (T := theory) (Ξ := Ξ) (Φ := Φ) Rule.trans (σ := three x y z)
    (typedThree (leSides d.form).1 (leSides d.form).2 (leSides e.form).2) ?_
  intro p i
  cases i with
  | here => exact d
  | there i =>
    cases i with
    | here => exact e
    | there i => nomatch i

def leAntisymm (d : Deriv theory Ξ Φ (le x y)) (e : Deriv theory Ξ Φ (le y x)) :
    Deriv theory Ξ Φ (.eq x y) := by
  refine Deriv.rule (T := theory) (Ξ := Ξ) (Φ := Φ) Rule.antisymm (σ := two x y)
    (typedTwo (leSides d.form).1 (leSides d.form).2) ?_
  intro p i
  cases i with
  | here => exact d
  | there i =>
    cases i with
    | here => exact e
    | there i => nomatch i

def leTotal (hx : Typed Ξ x interval) (hy : Typed Ξ y interval) :
    Deriv theory Ξ Φ (.disj (le x y) (le y x)) :=
  Deriv.rule (T := theory) (Ξ := Ξ) (Φ := Φ) Rule.total (σ := two x y) (typedTwo hx hy) (fun _ i => nomatch i)

def lower (hx : Typed Ξ x interval) : Deriv theory Ξ Φ (le zero x) :=
  Deriv.rule (T := theory) (Ξ := Ξ) (Φ := Φ) Rule.lower (σ := fun _ => x) (fun _ => hx) (fun _ i => nomatch i)

def upper (hx : Typed Ξ x interval) : Deriv theory Ξ Φ (le x one) :=
  Deriv.rule (T := theory) (Ξ := Ξ) (Φ := Φ) Rule.upper (σ := fun _ => x) (fun _ => hx) (fun _ i => nomatch i)

def distinct (d : Deriv theory Ξ Φ (.eq zero one)) : Deriv theory Ξ Φ .bot := by
  refine Deriv.rule (T := theory) (Ξ := Ξ) (Φ := Φ) Rule.distinct (σ := Fin.elim0) (fun i => Fin.elim0 i) ?_
  intro p i
  cases i with
  | here => exact d
  | there i => nomatch i

end RSTT.Simplicial
