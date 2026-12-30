import FlatParameters.GluingReindex
import FlatParameters.LimitParams

/-! Express dependent sum restriction in terms of tests on families.
The comparison uses the actual restriction function on both sides. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT Script Limits
open Sorting (bin)
set_option maxRecDepth 22000
set_option maxHeartbeats 3400000

def overSection (b p f : Script) := lam b fun i => bin p i (app f i)
def totalAt (b c p : Script) := lam b fun i => object c (app p i)
def forAll (a b j c p : Script) := piT (arr b c) fun f =>
  relativeAt a b j (overSection b p f)
def totalLaw (n : Nat) := displayShape n piT fun a b j c p =>
  arr (orth a b j c) (arr (forAll a b j c p) (relativeAt a b j (totalAt b c p)))

theorem totalSorted : Every .empty (totalLaw 0).read (.univ 1) :=
  verified (t := totalLaw 0) (a := U 1) 54 (by unfold derivable; decide +kernel)

theorem totalBeta : Conv (displaySumType 0).read (totalLaw 0).read := by
  iterate 6 apply Conv.bind (.refl _)
  apply Conv.bind
  · apply Conv.bind (.refl _)
    refine byTop ?_ ?_ rfl rfl
    · exact .bind (.refl _) (.symm .beta)
    · exact .bind (.refl _) (.trans (.two .beta .beta)
        (.symm (.trans .beta .beta)))
  · refine byTop ?_ ?_ rfl rfl
    · exact .bind (.refl _) (.symm .beta)
    · exact .bind (.refl _) (.trans (.bind (.refl _) (.two .beta (.refl _)))
        (.symm (.trans .beta .beta)))

theorem totalTyped (Γ : Env) : Judges Γ displayTotal (totalLaw 0).read :=
  (displayTotalTyped Γ).conv (totalSorted.closed 0 Γ) totalBeta

end RSTT.FlatParameters.Derivation.GluingHorn
