import FlatParameters.Glue39
import FlatParameters.NamesRestriction

/-! Apply the construction to a triangle in the syntactic classifier. -/
namespace RSTT.FlatParameters.Derivation.TriangleAssembly
open TT
open Triangle39 (base baseTyped)
set_option maxRecDepth 32000
set_option maxHeartbeats 5600000

def underlying (x d : Expr) := after (base x) TT.objects d
def supplied (x d : Expr) :=
  Glue36.Applied.choices (SmallNames.send (base x) d TT.objects Categories.decodeConditions)

theorem fromDiagram {Γ : Env} {x d e : Expr}
    (a4 : Judges Γ e (Glue36.A4.four 0)) (a5 : TotalContraction.Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ s => ∃ k, Judges Δ k s))
    (units : Probes.Comparison.Units Γ) (bnd : Probes.Descent.checks units)
    (hx : Judges (Γ.lock .flat) x (.univ 1))
    (hd : Judges (Γ.lock .flat) d ((base x).fn TT.cat)) :
    conclusion Γ x (underlying x d) (supplied x d) := by
  have h := baseTyped hx
  have a := Categories.objectsTyped (Γ.lock .flat)
  exact lemma39 a4 a5 a6 units bnd hx (h.after a hd)
    (SmallNames.sendTyped (Categories.categoryTyped _) h hd a (Categories.decoder _))

end RSTT.FlatParameters.Derivation.TriangleAssembly
