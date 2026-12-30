import FlatParameters.MatchingCriterion
import FlatParameters.UnaryLocality

/-! Distribute sections of dependent sums. For surjectivity
transport the marking over function eta before rebuilding the section. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT
open Script Sorting
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open Probes.Comparison (etaRule etaTerm etaTyped)
def families (k : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script) :=
  k (U 0) fun a => k (arr a (U 0)) fun p => k (familyType 0 a p) (body a p)
def gather (a p q : Script) := lam (combine a p q) fun s =>
  pair (collect a p q) (lam a fun x => fst (app s x)) (lam a fun x => snd (app s x))
def rebuild (a p q : Script) := lam (collect a p q) fun z =>
  lam a fun i => pair (sig (app p i) (app (app q i))) (app (fst z) i) (app (snd z) i)
def left := lam (extType 0) fun ext => lam etaRule fun e =>
  families lam fun a p q =>
    let d := lam a fun i => sig (app p i) (app (app q i))
    lam (combine a p q) fun s =>
      let t := app (rebuild a p q) (app (gather a p q) s)
      let h := lam a fun i => app (bin e (app p i) (app q i)) (app s i)
      app (bin (bin ext a d) t s) h
def leftType := families piT fun a p q => retracts (combine a p q) (gather a p q) (rebuild a p q)
def leftArgs := arr (extType 0) (arr etaRule leftType)
theorem leftChecked : Every .empty left.read leftArgs.read :=
  verified (t:=left) (a:=leftArgs) 90 (by unfold derivable; decide +kernel)

def right := lam (pairTransportType 0) fun transport =>
  families lam fun a p q =>
    let c := combine a p q
    let b := collect a p q
    let d := piT a (app p)
    let pred := lam d fun f => lam a fun x => bin q x (app f x)
    let g := gather a p q
    lam b fun z => split z (lam b (fiberT c g)) (lam d fun f =>
      lam (rearrange a q f) fun h =>
        let w := app (bin (app (bin transport d a) pred) (lam a (app f)) f) (eta f)
        let u := app w h
        let t := lam a fun x =>
          pair (sig (app p x) (app (app q x))) (app f x) (app (fst u) x)
        pair (fiberT c g (pair b f h)) t (snd u))
def rightType := families piT fun a p q => hits (combine a p q) (collect a p q) (gather a p q)
def rightArgs := arr (pairTransportType 0) rightType
theorem rightChecked : Every .empty right.read rightArgs.read :=
  verified (t:=right) (a:=rightArgs) 90 (by unfold derivable; decide +kernel)
def leftOp := bin left extProof etaTerm
def rightOp := app right (pairTransport 0)
theorem leftReady : Every .empty leftOp.read leftType.read := (leftChecked.app funext).app etaTyped
theorem rightReady : Every .empty rightOp.read rightType.read :=
  rightChecked.app pairTransportTyped

def distribute := lam (criterionType 0) fun k => lam leftType fun l => lam rightType fun r =>
  families lam fun a p q =>
    let apply := fun op => app (bin op a p) q
    let inv := bin (bin k (combine a p q) (collect a p q)) (gather a p q) (rebuild a p q)
    bin inv (apply l) (apply r)
def distributeType := families piT fun a p q => eqv (combine a p q) (collect a p q) (gather a p q)
def distArgs := arr (criterionType 0) (arr leftType (arr rightType distributeType))
theorem distChecked : Every .empty distribute.read distArgs.read :=
  verified (t:=distribute) (a:=distArgs) 90 (by unfold derivable; decide +kernel)
def distOp := Expr.two .app (evaluate distribute.read criterionOp leftOp.read) rightOp.read
theorem distTyped (Γ : Env) : Judges Γ distOp distributeType.read := by
  have k : Judges Γ distribute.read distArgs.read := distChecked.closed 0 Γ
  have l : Judges Γ leftOp.read leftType.read := leftReady.closed 0 Γ
  have r : Judges Γ rightOp.read rightType.read := rightReady.closed 0 Γ
  exact ((k.app (criterionTyped Γ)).app l).app r

end RSTT.FlatParameters.Derivation.Matching
