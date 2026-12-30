import FlatParameters.RhoPairPaths

/-! Reindex a family along an equivalence and replace each fiber by an equivalent fiber. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Outer

def indexData (n : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (U n) fun b => bind (arr a b) fun f =>
  bind (arr a (U n)) fun p => bind (arr b (U n)) fun q =>
  bind (eachMap a p (Actual.composite a f q)) (body a b f p q)
def mapSum (a b f p q h : Script) := lam (full a p) fun z =>
  pair (full b q) (app f (fst z)) (bin h (fst z) (snd z))
def indexType (n : Nat) := indexData n piT fun a b f p q h =>
  arr (eqv a b f) (arr (eachEquiv a p (Actual.composite a f q) h)
    (eqv (full a p) (full b q) (mapSum a b f p q h)))
def indexBody (n : Nat) := lam (totalType n) fun total =>
  lam (Vertical.liftType n) fun lift => lam (Actual.chain n) fun compose =>
  indexData n lam fun a b f p q h =>
    let r := Actual.composite a f q
    lam (eqv a b f) fun u => lam (eachEquiv a p r h) fun k =>
    let l := act total a p r h k
    let v := lam (full b q) fun z => app (Vertical.act lift a b f q z) (app u (fst z))
    Actual.chainAt compose (full a p) (full a r) (full b q) (totalAct a p r h)
      (Vertical.project a b f q) l v
def indexArgs (n : Nat) := arr (totalType n) (arr (Vertical.liftType n)
  (arr (Actual.chain n) (indexType n)))
theorem indexChecked : Every .empty (indexBody 0).read (indexArgs 0).read :=
  verified (t := indexBody 0) (a := indexArgs 0) 105 (by unfold derivable; decide +kernel)
def reindex (n : Nat) := Expr.two .app
  (evaluate (shift n (indexBody 0).read) (totalProof n) (shift n Vertical.liftProof.read))
  (Actual.composeEquiv n)
theorem reindexTyped0 (Γ : Env) : Judges Γ (reindex 0) (indexType 0).read :=
  (((indexChecked.closed 0 Γ).app (totalTyped Γ 0)).app
    (Vertical.liftTyped.closed 0 Γ)).app (Actual.composeTyped0 Γ)
theorem reindexTyped1 (Γ : Env) : Judges Γ (reindex 1) (indexType 1).read :=
  (((indexChecked.closed 1 Γ).app (totalTyped Γ 1)).app
    (Vertical.liftTyped.closed 1 Γ)).app (Actual.composeTyped1 Γ)
end Outer
end RSTT.FlatParameters.Derivation.Promotion.Rho
