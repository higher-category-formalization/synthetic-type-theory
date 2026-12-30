import FlatParameters.SingletonEvaluation
import FlatParameters.Diagram38Hom

/-! Specialization to decoded constant category diagrams and the calculation at a given family map. -/
namespace RSTT.FlatParameters.Derivation.SingletonMap
open TT
open Diagram38.Interval (X center walk xTyped centerTyped walkAt)
open RelativeGluing (Map sub_Map mapping)
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
set_option pp.maxSteps 1500

variable {Γ : Env} {a b h g z p : Expr}
open Diagram38.Projection (fixed fixedTyped)
def D (u : Expr) := Expr.two .app (RSTT.FlatParameters.post X TT.cat TT.objects) u
def maps (a b : Expr) := Map X (D (fixed a)) (D (fixed b))
def functors (a b : Expr) := (Expr.two .app TT.objects a).fn (.two .app TT.objects b)
def evaluation (a b : Expr) := ev (D (fixed a)) (D (fixed b))
def comparison (a b : Expr) := Expr.pack (equivType (maps a b) (functors a b))
  (evaluation a b) (evWitness (D (fixed a)) (D (fixed b)))

theorem DTyped {u : Expr} (hu : Judges Γ u (X.fn TT.cat)) :
    Judges Γ (D u) (X.fn (.univ 0)) :=
  ((xTyped Γ).post (Categories.categoryTyped Γ) (Categories.objectsTyped Γ)).applyFn hu

theorem fixedAt (a z : Expr) :
    Conv (.two .app (D (fixed a)) z) (.two .app TT.objects a) := by
  refine .trans (.two (postBeta _ _ _ _) (.refl _)) (.trans (afterBeta _ _ _ _) ?_)
  refine .two (.refl _) (.trans (.two (Diagram38.Interval.constantBeta _ _) (.refl _))
    (.trans .beta ?_))
  rw [Expr.sub_wk]
  exact .refl _
theorem fixedFunctions (a b : Expr) :
    Conv (functions (D (fixed a)) (D (fixed b))) (functors a b) :=
  .bind (fixedAt _ _) (convWk (fixedAt _ _))

theorem evaluationBeta (a b h : Expr) :
    Conv (.two .app (.one .fst (comparison a b)) h) (.two .app h center) :=
  .trans (.two .fst (.refl _)) (evBeta _ _ _)

variable (ha : Judges Γ a TT.cat) (hb : Judges Γ b TT.cat)
include ha hb

theorem mapsTyped : Judges Γ (maps a b) (.univ 1) :=
  mapSort (DTyped (fixedTyped ha)) (DTyped (fixedTyped hb))
theorem functorsTyped : Judges Γ (functors a b) (.univ 0) :=
  ((Categories.objectsTyped Γ).applyFn ha).fn ((Categories.objectsTyped Γ).applyFn hb)

theorem evaluationTyped : Judges Γ (evaluation a b) ((maps a b).fn (functors a b)) :=
  (evTyped (DTyped (fixedTyped ha)) (DTyped (fixedTyped hb))).conv
    ((mapsTyped ha hb).fn (functorsTyped ha hb)) (.bind (.refl _) (convWk (fixedFunctions _ _)))

theorem comparisonTyped : Judges Γ (comparison a b) (equivType (maps a b) (functors a b)) :=
  packEquiv (mapsTyped ha hb) (functorsTyped ha hb) (evaluationTyped ha hb)
    ((evEquiv (DTyped (fixedTyped ha)) (DTyped (fixedTyped hb))).conv
      (invertibleTyped (mapsTyped ha hb) (functorsTyped ha hb) (evaluationTyped ha hb))
      (.bind (fixedFunctions _ _) (.refl _)))

end RSTT.FlatParameters.Derivation.SingletonMap
