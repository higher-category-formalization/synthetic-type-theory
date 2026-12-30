import FlatParameters.AnchorSection
import FlatParameters.QinvRule

namespace RSTT.FlatParameters.Derivation.AnchoredSections
open TT Script Sorting
set_option maxRecDepth 18000
set_option maxHeartbeats 4100000

/-! The two triangles give contractible fibers for the displayed map itself. -/

def equivalenceType (n : Nat) := parameters n piT fun a u b x =>
  eqv (space n a u b x) (Segment.based a u b x) (collect n a u b x)

def combine (n : Nat) := lam (retractionType n) fun l => lam (sectionType n) fun r =>
  lam (qinvType n) fun q => parameters n lam fun a u b x =>
    let t := bin q (space n a u b x) (Segment.based a u b x)
    let k := bin t (collect n a u b x) (rebuild n a u b x)
    bin k (bin (bin l a u) b x) (bin (bin r a u) b x)

def equivalenceInputs (n : Nat) :=
  arr (retractionType n) (arr (sectionType n) (arr (qinvType n) (equivalenceType n)))

theorem combineChecked : Every .empty (combine 0).read (equivalenceInputs 0).read :=
  verified (t:=combine 0) (a:=equivalenceInputs 0) 90 (by unfold derivable; decide +kernel)

def fromTriangles := bin (combine 0) retract recover
theorem fromTrianglesReady :
    Every .empty fromTriangles.read (arr (qinvType 0) (equivalenceType 0)).read :=
  (combineChecked.app retractReady).app recoverReady

def equivalence (n : Nat) := Expr.two .app (shift n fromTriangles.read) (qinvRule n).read

theorem isEquiv (Γ : Env) (n : Nat) :
    Judges Γ (equivalence n) (equivalenceType n).read := by
  have h : Judges Γ (shift n fromTriangles.read)
      ((qinvType n).read.fn (equivalenceType n).read) :=
    fromTrianglesReady.closed n Γ
  exact h.applyFn (qinv Γ n)

end RSTT.FlatParameters.Derivation.AnchoredSections
