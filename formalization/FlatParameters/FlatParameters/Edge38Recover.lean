import FlatParameters.Edge38
import FlatParameters.Edge38Line
import FlatParameters.Diagram38

/-! Evaluation of the forward classification record at a parameter agrees
by conversion with reading the corresponding edge of Cat. -/
namespace RSTT.FlatParameters.Derivation.Edge38
open TT Diagram38
open RelativeGluing (Product sub_Product)
set_option maxRecDepth 33000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 1300

namespace Extract
theorem endValue (x d z t : Expr) :
    Conv (side x (decoded x d) z t) (atEnd (line x d z) t) :=
  .trans (.two (postBeta _ _ _ _) (.refl _)) (.trans (afterBeta _ _ _ _)
    (.two (.refl _) (afterBeta _ _ _ _).symm))

theorem chosen (x d z : Expr) :
    Conv (choose x (witness x d) z) (.two .app Edge38.lift (line x d z)) :=
  .trans (afterBeta _ _ _ _) (.two (.refl _) (powBeta _ _ _))

theorem toSend (x d z : Expr) :
    Conv (value (side x (decoded x d) z (.basic .lo)) (choose x (witness x d) z))
      (send (line x d z)) := by
  have h := convWk (chosen x d z)
  have k : Edge38.lift.wk 0 = Edge38.lift := by
    rw [wk_subst]
    exact constSub _ (Categories.decoderCoherent .empty)
  change Conv _ (.two .app (Edge38.lift.wk 0) ((line x d z).wk 0)) at h
  rw [k] at h
  exact .bind (endValue _ _ _ _) (.two (.one (.two h (.refl _))) (.refl _))

theorem project (x d z : Expr) :
    Conv (projection x (decoded x d) (witness x d) z) (Edge38.view (line x d z)) := by
  have h := endValue x d z (.basic .lo)
  have k := endValue x d z (.basic .hi)
  exact .pack (.refl _) h (.pack (.bind (.refl _) (.bind (convWk h) (.refl _))) k
    (toSend _ _ _))
end Extract

theorem recover (x d z : Expr) :
    Conv (.two .app (.one .fst (.two .app (Diagram38.map x) d)) z)
      (.two .app Edge38.read (line x d z)) :=
  .trans (.two (Diagram38.action _ _) (.refl _)) (.trans (Extract.compute _ _ _ _)
    (.trans (Extract.project _ _ _) (Edge38.beta _).symm))

end RSTT.FlatParameters.Derivation.Edge38
