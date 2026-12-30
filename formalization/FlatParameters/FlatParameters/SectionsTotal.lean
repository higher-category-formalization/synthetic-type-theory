import FlatParameters.PairTransport

/-! Contractible total spaces of sections. The inverse construction
uses the lift over η of the first function before pairing pointwise. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def familyType (i : Nat) (a p : Script) := piT a fun x => arr (app p x) (U i)
def combine (a p q : Script) := piT a fun x => sig (app p x) (app (app q x))
def rearrange (a q f : Script) :=
  piT a fun x => app (app q x) (app f x)
def collect (a p q : Script) := sig (piT a (app p)) (rearrange a q)
def collectType (i : Nat) := piT (U i) fun a => piT (arr a (U i)) fun p =>
  piT (familyType i a p) fun q => arr (contr (combine a p q)) (contr (collect a p q))

def collectBody (i : Nat) := lam (pairTransportType i) fun liftPair =>
  lam (U i) fun a => lam (arr a (U i)) fun p =>
  lam (familyType i a p) fun q =>
  let e := combine a p q
  let b := collect a p q
  let d := piT a (app p)
  let pred := lam d fun f => lam a fun x => app (app q x) (app f x)
  let gather := lam e fun s =>
    pair b (lam a fun x => fst (app s x)) (lam a fun x => snd (app s x))
  lam (contr e) fun c =>
  let center := app gather (fst c)
  pair (contr b) center (lam b fun z =>
    split z (lam b (path center)) (lam d fun f =>
      lam (rearrange a q f) fun h =>
        let ef := lam a (app f)
        let k := app (app (app liftPair d) a) pred
        let w := app (app (app (app k ef) f) (eta f)) h
        let t := lam a fun x =>
          pair (sig (app p x) (app (app q x))) (app f x) (app (fst w) x)
        joinPath i b center (app gather t) (pair b f h)
          (ap gather (app (snd c) t)) (snd w)))

def collectInputs (i : Nat) := arr (pairTransportType i) (collectType i)
theorem collectBodyTyped :
    Every .empty (collectBody 0).read (collectInputs 0).read :=
  verified (t := collectBody 0) (a := collectInputs 0) 80 (by unfold derivable; decide +kernel)

def collectProof := app (collectBody 0) (pairTransport 0)
theorem collectTyped : Every .empty collectProof.read (collectType 0).read :=
  collectBodyTyped.app pairTransportTyped

end RSTT.FlatParameters.Derivation
