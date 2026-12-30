import FlatParameters.Glue36Base
import FlatParameters.Glue36Flat

/-! Specialize the stationary comparison to the upper endpoint of the actual split map. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Open
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

theorem unitSort (Γ : Env) (n : Nat) : Judges (point Γ n) (unit 4) (.univ 0) := by
  have z : Judges ((point Γ n).bind (upper 4)) (initialPoint 5) (upper 5) := .here
  have d := (((shiftReady Γ n).app (.basic .hi)).wk (upper 4)).app z
  exact .pi (topReady Γ n) (Judges.ident ((topReady Γ n).wk (upper 4)) d z)

theorem upperSort (Γ : Env) (n : Nat) : Judges (point Γ n) (literal hi 4) (.univ 0) :=
  literalReady Γ n (j:=hi) (.basic .hi)

theorem oneConditional (Γ : Env) (n : Nat) :
    Judges (point Γ n) (atEnd true) (arr unit (literal hi) 4) := by
  have h : Judges (point Γ n) (atEnd true) ((unit 4).fn (raw hi 4)) := after Γ n
  have d : Conv ((unit 4).fn (raw hi 4)) ((unit 4).fn (literal hi 4)) :=
    .bind (.refl _) (convWk hiBeta)
  exact h.conv ((unitSort Γ n).fn (upperSort Γ n)) d

end RSTT.FlatParameters.Derivation.Glue36.Open
