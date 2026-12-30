import FlatParameters.ColimitSearch
import TriangulatedSyntax.Primitives
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

open TT.Induction

theorem pushoutChecked :
    Every .empty (pushout 0 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem pushoutTyped (Γ : Env) (i : Nat) :
    Judges Γ (pushout i 0) (.univ (i+1)) :=
  pushoutChecked.closed i Γ

theorem coproductChecked :
    Every .empty (coproduct 0 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem coproductTyped (Γ : Env) (i : Nat) :
    Judges Γ (coproduct i 0) (.univ (i+1)) :=
  coproductChecked.closed i Γ

theorem truncationChecked :
    Every .empty (truncation 0 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem truncationTyped (Γ : Env) (i : Nat) :
    Judges Γ (truncation i 0) (.univ (i+1)) :=
  truncationChecked.closed i Γ

end RSTT.FlatParameters.Derivation
