import FlatParameters.AnchoredSections

namespace RSTT.FlatParameters.Derivation.AnchoredSections
open TT Script Sorting
set_option maxRecDepth 18000
set_option maxHeartbeats 4100000

/-! The other triangle uses the pointed-section path rule. Its homotopy is
pointwise reflexivity and its basepoint equation reduces by path induction. -/

def roundTrip (n : Nat) (a u b x z : Script) :=
  path (app (collect n a u b x) (app (rebuild n a u b x) z)) z

def sectionType (n : Nat) := parameters n piT fun a u b x =>
  piT (Segment.based a u b x) (roundTrip n a u b x)

def sectionBody (n : Nat) := lam (Segment.homotopyType n) fun d =>
  parameters n lam fun a u b x =>
    let B := Segment.based a u b x
    lam B fun z => split z (lam B (roundTrip n a u b x))
      (lam (Segment.sections a u) fun f => lam (path (app f b) x) fun r =>
        let h := lam a fun i => refl (app f i)
        let k := bin (bin (bin d a u) b x) (lam a (app f)) f
        app (bin (app k h) r r) (refl r))

def sectionInputs (n : Nat) := arr (Segment.homotopyType n) (sectionType n)

theorem sectionChecked : Every .empty (sectionBody 0).read (sectionInputs 0).read :=
  verified (t:=sectionBody 0) (a:=sectionInputs 0) 90 (by unfold derivable; decide +kernel)

def recover := app (sectionBody 0) Segment.basedExt
theorem recoverReady : Every .empty recover.read (sectionType 0).read :=
  sectionChecked.app Segment.basedExtTyped

theorem recoverTyped (Γ : Env) (n : Nat) :
    Judges Γ (shift n recover.read) (sectionType n).read :=
  recoverReady.closed n Γ

end RSTT.FlatParameters.Derivation.AnchoredSections
