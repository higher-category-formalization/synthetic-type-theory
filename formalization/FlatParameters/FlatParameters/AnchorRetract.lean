import FlatParameters.AnchorPoint

namespace RSTT.FlatParameters.Derivation.AnchoredSections
open TT Script Sorting
set_option maxRecDepth 18000
set_option maxHeartbeats 4100000

def retraction (n : Nat) :=
  lam (extType n) fun e => lam (pointType n) fun h =>
  parameters n lam fun a u b x => lam (space n a u b x) fun s =>
    let p := lam a (Limits.anchored n a u b x)
    let f := app (rebuild n a u b x) (app (collect n a u b x) s)
    app (bin (bin e a p) f s) (app (bin (bin h a u) b x) s)

def retractionType (n : Nat) :=
  parameters n piT fun a u b x => piT (space n a u b x) fun s =>
    path (app (rebuild n a u b x) (app (collect n a u b x) s)) s

def retractionInputs (n : Nat) := arr (extType n) (arr (pointType n) (retractionType n))

theorem retractionChecked : Every .empty (retraction 0).read (retractionInputs 0).read :=
  verified (t:=retraction 0) (a:=retractionInputs 0) 90 (by unfold derivable; decide +kernel)

def retract := bin (retraction 0) extProof atPoints
theorem retractReady : Every .empty retract.read (retractionType 0).read :=
  (retractionChecked.app funext).app atPointsReady

theorem retractTyped (Γ : Env) (n : Nat) :
    Judges Γ (shift n retract.read) (retractionType n).read :=
  retractReady.closed n Γ

end RSTT.FlatParameters.Derivation.AnchoredSections
