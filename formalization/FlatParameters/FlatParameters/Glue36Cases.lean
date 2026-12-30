import FlatParameters.Glue36Push

/-! Derive the dependent interval case rule under LICS Axiom 4. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace A4
def rule := sides I lo hi (flat I) (out I)
def afterEndpoints :=
  arr (over I lo hi one edge) (arr test (arr four rule))
def prepare :=
  let a := six derive I lo hi one edge (flat twoPoints)
  Disjunction.four a (flat I) mapped (out twoPoints) (out I)
def operation := two prepare sectionOver (fun _ => squareOp)
theorem atEndpoints (Γ : Env) : Judges Γ (prepare 0) (afterEndpoints 0) := by
  have k : Judges Γ (derive 0) (derivation 0) := checked.closed 0 Γ
  have t := (((k.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .unit)
  have q := ((t.app (edgeTyped Γ)).app (.flat (twoTyped _))).app (.flat (.basic .interval))
  have m := q.app (.mapFlat (edgeTyped _))
  have u := m.app (.lam (.flat (twoTyped _)) (.out .here))
  exact u.app (.lam (.flat (.basic .interval)) (.out .here))

theorem casesTyped (Γ : Env) : Judges Γ (operation 0) (arr four rule 0) :=
  ((atEndpoints Γ).app (sectionTyped Γ)).app (testTyped Γ)
end A4

end RSTT.FlatParameters.Derivation.Glue36
