import FlatParameters.HornDecoration
import FlatParameters.TotalMap
import FlatParameters.FactorCompose

/-! Total maps over a varying base, with the forward action on each displayed pair specified. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Arrow
open Script Sorting

def pull (x f e : Script) := lam x fun a => app e (app f a)
def total (x d : Script) := sig x (app d)
def combined (x y f d e k : Script) := lam (total x d) fun w =>
  pair (total y e) (app f (fst w)) (bin k (fst w) (snd w))
def inputs (n : Nat) (b : Script → (Script → Script) → Script)
    (u : Script → Script → Script → Script → Script → Script → Script) :=
  b (U n) fun x => b (U n) fun y => b (arr x y) fun f =>
  b (arr x (U n)) fun d => b (arr y (U n)) fun e =>
  b (eachMap x d (pull x f e)) (u x y f d e)
def combinedType (n : Nat) := inputs n piT fun x y f d e k =>
  arr (eqv x y f) (arr (eachEquiv x d (pull x f e) k)
    (eqv (total x d) (total y e) (combined x y f d e k)))
def combinedBody (n : Nat) := lam (Slice.extendType n) fun extend =>
  lam (totalType n) fun fiberwise => lam (Factor.composeType n) fun compose =>
  inputs n lam fun x y f d e k =>
    let m := pull x f e
    lam (eqv x y f) fun p => lam (eachEquiv x d m k) fun q =>
      let l := app (bin (bin fiberwise x d) m k) q
      let r := app (bin (bin extend x y) f e) p
      let a := bin (bin compose (total x d) (total x m)) (total y e) (totalAct x d m k)
      app (bin a (Vertical.project x y f e) l) r
def combinedInputs (n : Nat) := arr (Slice.extendType n)
  (arr (totalType n) (arr (Factor.composeType n) (combinedType n)))
theorem combinedBodyTyped : Every .empty (combinedBody 0).read (combinedInputs 0).read :=
  verified (t := combinedBody 0) (a := combinedInputs 0) 80 (by unfold derivable; decide +kernel)



def combinedStep := app (combinedBody 0) Slice.extend
def combinedOp := evaluate (shift 0 combinedStep.read) (totalProof 0) Factor.composite
theorem combinedTyped (Γ : Env) : Judges Γ combinedOp (combinedType 0).read := by
  have k : Judges Γ (shift 0 combinedStep.read) ((totalType 0).read.fn
      ((Factor.composeType 0).read.fn (combinedType 0).read)) :=
    (combinedBodyTyped.app Slice.extendTyped).closed 0 Γ
  exact (k.applyFn (totalTyped Γ 0)).applyFn (Factor.compositeTyped Γ)
end Arrow
end RSTT.FlatParameters.Derivation
