import FlatParameters.ArrowSwap

/-! Change of a marked first edge and of an arrow depending on its underlying section. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Arrow
open Script Sorting

def layer (x p d : Script) := lam (total x p) fun z => app d (fst z)
def displayed (x y p q _d e f : Script) :=
  pull (total x p) f (layer y q e)
def decorated (x y p q d e f k : Script) :=
  let m := combined (total x p) (total y q) f (layer x p d) (layer y q e) k
  Factor.twice (outer x d p) (Factor.twice (outer x d p) (flip x d p) m) (flip y q e)
def dataAt (n : Nat) (b : Script → (Script → Script) → Script)
    (r : Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  b (U n) fun x => b (U n) fun y => b (arr x (U n)) fun p => b (arr y (U n)) fun q =>
  b (arr x (U n)) fun d => b (arr y (U n)) fun e => b (arr (total x p) (total y q)) fun f =>
  b (eachMap (total x p) (layer x p d) (displayed x y p q d e f)) (r x y p q d e f)
def ruleAt (n : Nat) := dataAt n piT fun x y p q d e f k =>
  arr (eqv (total x p) (total y q) f)
    (arr (eachEquiv (total x p) (layer x p d) (displayed x y p q d e f) k)
       (eqv (outer x d p) (outer y e q) (decorated x y p q d e f k)))
def bodyAt (n : Nat) := lam (flipType n) fun w => lam (combinedType n) fun t =>
  lam (Factor.composeType n) fun c =>
  dataAt n lam fun x y p q d e f k =>
   lam (eqv (total x p) (total y q) f) fun l =>
   lam (eachEquiv (total x p) (layer x p d) (displayed x y p q d e f) k) fun r =>
    let m := combined (total x p) (total y q) f (layer x p d) (layer y q e) k
    let h := bin (bin (bin (bin t (total x p) (total y q)) f (layer x p d)) (layer y q e) k) l r
    let a := bin (bin c (outer x d p) (outer x p d)) (outer y q e) (flip x d p)
    let u := app (bin a m (app (bin w x d) p)) h
    let b := bin (bin c (outer x d p) (outer y q e)) (outer y e q)
      (Factor.twice (outer x d p) (flip x d p) m)
    app (bin b (flip y q e) u) (app (bin w y q) e)
def argsAt (n : Nat) := arr (flipType n)
  (arr (combinedType n) (arr (Factor.composeType n) (ruleAt n)))
theorem bodyAtTyped : Every .empty (bodyAt 0).read (argsAt 0).read :=
  verified (t := bodyAt 0) (a := argsAt 0) 80 (by unfold derivable; decide +kernel)


def decoratedOp := Expr.two .app (evaluate (shift 0 (bodyAt 0).read) flipOp combinedOp)
  Factor.composite
theorem decoratedTyped (Γ : Env) : Judges Γ decoratedOp (ruleAt 0).read := by
  have t : Judges Γ (shift 0 (bodyAt 0).read) ((flipType 0).read.fn ((combinedType 0).read.fn
       ((Factor.composeType 0).read.fn (ruleAt 0).read))) := bodyAtTyped.closed 0 Γ
  exact ((t.applyFn (flipTyped Γ)).applyFn (combinedTyped Γ)).applyFn (Factor.compositeTyped Γ)
end Arrow
end RSTT.FlatParameters.Derivation
