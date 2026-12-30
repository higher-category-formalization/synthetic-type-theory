import FlatParameters.HomEndpoints
import FlatParameters.Diagram38Hom

/-! Specialize the endpoint comparison to classification at Cat. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Projection
open TT LICS.Mode
set_option maxRecDepth 20000
set_option maxHeartbeats 4300000

variable {Γ : Env} {a b p : Expr}

theorem evalCat : HomEndpoints.eval TT.cat = eval := by
  rw [HomEndpoints.eval,Expr.constant_wk TT.cat_typed.scope]
  rfl

theorem jointCat (a b : Expr) : HomEndpoints.joint TT.cat a b = Hom a b := by
  rw [HomEndpoints.joint,evalCat]
  rfl

theorem separateTyped (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat) :
    Judges Γ (HomEndpoints.comparison 1 TT.cat a b)
      (equivType (Hom a b) (HomEndpoints.separate TT.cat a b)) := by
  rw [← jointCat]
  exact HomEndpoints.comparisonTyped (Categories.categoryTyped Γ) ha hb

theorem separateHom (ht : Judges Γ p (Reverse.conclusion Interval.X))
    (ha : Judges (Γ.lock flat) a TT.cat) (hb : Judges (Γ.lock flat) b TT.cat) :
    ∃ t, Judges Γ t (equivType (.one .flat (HomEndpoints.separate TT.cat a b))
      (.one .flat (Fibers.arrows Interval.X (fixed a) (fixed b)))) := by
  obtain ⟨_,h⟩ := hom ht ha hb
  have x := homTyped ha hb
  have y := HomEndpoints.separateTyped (Categories.categoryTyped _) ha hb
  have l := FlatEquiv.mapTyped y x (Equiv.symmTyped x y (separateTyped ha hb))
  exact ⟨_,Equiv.composeTyped (.flat y) (.flat x) (.flat (diagramsTyped ha hb)) l h⟩

end RSTT.FlatParameters.Derivation.Diagram38.Projection
