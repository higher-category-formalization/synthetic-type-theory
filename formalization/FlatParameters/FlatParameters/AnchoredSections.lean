import FlatParameters.AnchorRetract

namespace RSTT.FlatParameters.Derivation.AnchoredSections
open TT Script Sorting
set_option maxRecDepth 18000
set_option maxHeartbeats 4100000

/-! Collecting all underlying values and the reflexive marking
reflects equality of sections over an arbitrary type. -/

def reflects (a f : Script) :=
  piT a fun s => piT a fun t => arr (path (app f s) (app f t)) (path s t)

def pullback (n : Nat) :=
  lam (U n) fun a => lam (U n) fun b => lam (arr a b) fun f => lam (arr b a) fun g =>
  lam (piT a fun s => path (app g (app f s)) s) fun h =>
  lam a fun s => lam a fun t => lam (path (app f s) (app f t)) fun q =>
    let u := app g (app f s)
    let v := app g (app f t)
    joinPath n a s u t (reversePath n a u s (app h s))
      (joinPath n a u v t (ap g q) (app h t))

def pullbackType (n : Nat) :=
  piT (U n) fun a => piT (U n) fun b => piT (arr a b) fun f => piT (arr b a) fun g =>
  arr (piT a fun s => path (app g (app f s)) s) (reflects a f)

theorem pullbackChecked : Every .empty (pullback 0).read (pullbackType 0).read :=
  verified (t:=pullback 0) (a:=pullbackType 0) 90 (by unfold derivable; decide +kernel)

def reflectTerm (n : Nat) :=
  lam (pullbackType n) fun k => lam (retractionType n) fun z =>
  parameters n lam fun a u b x =>
    let c := bin k (space n a u b x) (Segment.based a u b x)
    app (bin c (collect n a u b x) (rebuild n a u b x)) (bin (bin z a u) b x)

def statement (n : Nat) := parameters n piT fun a u b x =>
  reflects (space n a u b x) (collect n a u b x)
def reflectInputs (n : Nat) := arr (pullbackType n) (arr (retractionType n) (statement n))

theorem reflectChecked : Every .empty (reflectTerm 0).read (reflectInputs 0).read :=
  verified (t:=reflectTerm 0) (a:=reflectInputs 0) 90 (by unfold derivable; decide +kernel)

def proof := bin (reflectTerm 0) (pullback 0) retract

theorem ready : Every .empty proof.read (statement 0).read :=
  (reflectChecked.app pullbackChecked).app retractReady

theorem result (Γ : Env) (n : Nat) :
    Judges Γ (shift n proof.read) (statement n).read := ready.closed n Γ

end RSTT.FlatParameters.Derivation.AnchoredSections
