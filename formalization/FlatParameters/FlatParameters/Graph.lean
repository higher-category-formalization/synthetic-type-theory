import FlatParameters.Fiberwise

/-! A map is recovered by adding up its homotopy fibers. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def graph (a c f : Script) := sig c (fiberT a f)
def toGraph (a c f : Script) := lam a fun x =>
  pair (graph a c f) (app f x) (pair (fiberT a f (app f x)) x (refl (app f x)))
def fromGraph (a c f : Script) := lam (graph a c f) fun z => fst (snd z)

def graphLaw (i : Nat) (a c f : Script) :=
  let h := graph a c f
  let e := toGraph a c f
  let motive := lam h fun z => path (app e (fst (snd z))) z
  lam h fun z => split z motive (lam c fun y =>
    let k := fiberT a f y
    let m := lam k fun w => path (app e (fst w)) (pair h y w)
    lam k fun w => split w m (lam a fun x => lam (path (app f x) y) fun p =>
      elim i c (app f x)
        (lam c fun v => lam (path (app f x) v) fun q =>
          path (app e x) (pair h v (pair (fiberT a f v) x q)))
        (refl (app e x)) y p))

def graphType (i : Nat) := piT (U i) fun a => piT (U i) fun c =>
  piT (arr a c) fun f => equiv a (graph a c f)
def graphInputs (i : Nat) := arr (qinvType i) (graphType i)
def graphBody (i : Nat) := lam (qinvType i) fun convert =>
  lam (U i) fun a => lam (U i) fun c => lam (arr a c) fun f =>
  let h := graph a c f
  let e := toGraph a c f
  let d := fromGraph a c f
  let v := app (app (app (app convert a) h) e) d
  pair (equiv a h) e (app (app v (lam a refl)) (graphLaw i a c f))

theorem graphBodyTyped :
    Every .empty (graphBody 0).read (graphInputs 0).read :=
  verified (t := graphBody 0) (a := graphInputs 0) 80 (by unfold derivable; decide +kernel)

def graphProof (i : Nat) := Expr.two .app (shift i (graphBody 0).read) (qinvRule i).read

theorem graphTyped (Γ : Env) (i : Nat) : Judges Γ (graphProof i) (graphType i).read := by
  have t : Judges Γ (shift i (graphBody 0).read) ((qinvType i).read.fn (graphType i).read) :=
    graphBodyTyped.closed i Γ
  exact t.applyFn (qinv Γ i)

end RSTT.FlatParameters.Derivation
