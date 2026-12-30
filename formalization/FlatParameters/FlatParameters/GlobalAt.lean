import FlatParameters.GlobalSelected

namespace RSTT.FlatParameters.Derivation.Promotion.DiagramTest
open TT TT.Form TT.Induction Disjunction Horn Geometry Extension
set_option maxRecDepth 32000
set_option maxHeartbeats 9400000

open Squares
def name := Expr.bind .lam (.univ 1) (.bind .lam parameter (G 2))
def signature := Expr.bind .pi (.univ 1) (parameter.fn (.univ 1))
def globalLifts (x h : Expr) := evaluate name x h

theorem nameTyped (Γ : Env) : Judges Γ name signature :=
  .lam (.typeU 1) (.lam (Judges.fn Judges.here (.typeU 0)) (gTyped Γ))

variable {Γ : Env} {x h r v : Expr}
theorem globalLiftsTyped (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn (.univ 0))) :
    Judges Γ (globalLifts x h) (.univ 1) := by
  have k := (nameTyped Γ).app hx
  rw [← sub_replace,sub_fn] at k
  change Judges Γ _ ((sub _ ((Expr.var 0).fn (.univ 0))).fn (.univ 1)) at k
  rw [sub_fn] at k
  exact k.applyFn hh

theorem subGlobal (s : Sub) (x h : Expr) :
    sub s (globalLifts x h) = globalLifts (sub s x) (sub s h) := by
  simp only [globalLifts,evaluate,sub,constSub s (nameTyped .empty)]
theorem subLocal (s : Sub) (x h : Expr) :
    sub s (Categories.coherent x h) = Categories.coherent (sub s x) (sub s h) := by
  simp only [Categories.coherent,Transpose.tested,Display.sub_sections,
    Transpose.sub_act,Transpose.sub_cubes,constSub s (Categories.liftsTyped .empty)]
theorem atNamed (Γ : Env) :
    Judges (assumptions Γ) promote (equivType underlying (globalLifts (X 4) (A 4))) := by
  have t := globalLiftsTyped (((Squares.pointTyped Γ 1).wk completeness).wk innerness)
    (((familyTyped Γ 1).wkFn completeness).wkFn innerness)
  exact (compareTyped Γ).conv (equivTyped (choicesTyped Γ 1) t)
    (equivCongr (.refl _) (.symm (.trans (.two .beta (.refl _)) .beta)))

open Transpose (add)
def emptySub : Sub := fun _ => .univ 0
def place (x h r v : Expr) := add (add (add (add emptySub x) h) r) v
def atFamily (x h r v : Expr) := sub (place x h r v) promote

theorem specialize (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn (.univ 0)))
    (hr : Judges Γ r (Categories.pointRezk x h)) (hv : Judges Γ v (Triangle.inner x h)) :
    Judges Γ (atFamily x h r v) (equivType (Categories.coherent x h) (globalLifts x h)) := by
  have u : SubOK (assumptions .empty) Γ (place x h r v) := by
    unfold assumptions Squares.base place
    refine @Transpose.extend _ _ _ _ .plain _ ?_ ?_
    · refine @Transpose.extend _ _ _ _ .plain _ ?_ ?_
      · refine @Transpose.extend _ _ _ _ .plain _ ?_ ?_
        · refine @Transpose.extend _ _ _ _ .plain _ ?_ hx
          intro k a ρ z
          cases z.1
        · change Judges _ _ (sub _ ((Expr.var 0).fn (.univ 0)))
          rw [sub_fn]
          exact hh
      · simp only [completeness,Categories.pointRezk,Display.sub_sections,
          constSub _ (Categories.rezkTyped .empty)]
        exact hr
    · simp only [innerness,Triangle.inner,Triangle.sub_allTriangles,
        constSub _ (Triangle.hornTestTyped .empty)]
      exact hv
  have k := (atNamed .empty).replace u
  rw [sub_equivType,underlying,subLocal,subGlobal] at k
  exact k

end RSTT.FlatParameters.Derivation.Promotion.DiagramTest
