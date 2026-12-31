import FlatParameters.Triangle39Rows

/-! Formation and evaluation of the map from the upper restriction to the constant last vertex. -/
namespace RSTT.FlatParameters.Derivation.Triangle39
open TT
open RelativeGluing (Product sub_Product productTyped)
open Triangle (I shape first second shapeTyped)
set_option maxRecDepth 32000
set_option maxHeartbeats 3400000
set_option pp.maxSteps 1500
variable {Γ : Env} {x u a b i j z t p : Expr}
open RelativeGluing (Map sub_Map)
open Glue36
variable {w v h : Expr}
open MarkedRows (pulled pulledTyped fstPoint)
theorem wkProd (x : Expr) : (Product x).wk 0 = Product (x.wk 0) := by
  simp only [wk_subst,sub_Product]
theorem wkFamily (ha : Judges Γ a ((base x).fn (.univ 0))) (t : Expr) :
    Judges (Γ.bind t) (a.wk 0) ((base (x.wk 0)).fn (.univ 0)) := by
  have k := ha.wkFn t
  rw [wkBase] at k
  exact k

theorem wkPull (x a : Expr) : (pull x a).wk 0 = pull (x.wk 0) (a.wk 0) := by
  simp only [wk_subst,sub_pull]
theorem wkHigh (x a : Expr) : (highRow x a).wk 0 = highRow (x.wk 0) (a.wk 0) := by
  simp only [wk_subst,sub_highRow]
theorem wkLow (x a : Expr) : (lowRow x a).wk 0 = lowRow (x.wk 0) (a.wk 0) := by
  simp only [wk_subst,sub_lowRow]
theorem wkLast (x a : Expr) :
    (pulled x (a₂ x a)).wk 0 = pulled (x.wk 0) (a₂ (x.wk 0) (a.wk 0)) := by
  simp only [wk_subst,MarkedRows.sub_pulled,sub_a₂]
theorem wkBranch (x a u : Expr) :
    (branch x a u).wk 0 = branch (x.wk 0) (a.wk 0) (u.wk 0) := by
  simp only [wk_subst,sub_branch]
theorem wkCoordinates (i j : Expr) :
    (coordinates i j).wk 0 = coordinates (i.wk 0) (j.wk 0) := by
  simp only [wk_subst,sub_coordinates]

theorem pulledBeta (x a z : Expr) :
    Conv (.two .app (pulled x (a₂ x a)) z)
      (.two .app a (point x (.one .fst z) (coordinates hi hi))) := by
  refine .trans .beta ?_
  rw [RelativeGluing.atFirst,Expr.subst,Expr.sub_wk]
  exact a₂Beta _ _ _

theorem shiftDomain (x a z : Expr) :
    Conv (.two .app (highRow x a) z)
      (.two .app (branch x a (.one .fst z)) (coordinates (.one .snd z) hi)) :=
  .trans (highRowBeta _ _ _) (branchBeta _ _ _ _).symm
theorem shiftTarget (x a z : Expr) :
    Conv (.two .app (pulled x (a₂ x a)) z)
      (.two .app (branch x a (.one .fst z)) (coordinates hi hi)) :=
  .trans (pulledBeta _ _ _) (branchBeta _ _ _ _).symm

variable (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
include hx ha

theorem a₂Typed : Judges Γ (a₂ x a) (x.fn (.univ 0)) :=
  .lam hx ((wkFamily ha _).applyFn
    (pointTyped (hx.wk _) .here (coordinatesTyped (.basic .hi) (.basic .hi))))
theorem lowRowTyped : Judges Γ (lowRow x a) ((Product x).fn (.univ 0)) := by
  rw [lowFormula,wkPull]
  exact .lam (productTyped hx) ((pullTyped (hx.wk _) (wkFamily ha _)).applyFn
    (Cocart.putTyped (productTyped (hx.wk _)) (.basic .interval) (fstPoint Γ x) (.basic .lo)))
theorem highRowTyped : Judges Γ (highRow x a) ((Product x).fn (.univ 0)) := by
  rw [highFormula,wkPull]
  exact .lam (productTyped hx) ((pullTyped (hx.wk _) (wkFamily ha _)).applyFn
    (Cocart.putTyped (productTyped (hx.wk _)) (.basic .interval) (fstPoint Γ x) (.basic .hi)))
theorem branchTyped (hu : Judges Γ u x) :
    Judges Γ (branch x a u) (shape.fn (.univ 0)) :=
  .lam (shapeTyped Γ) ((wkFamily ha _).applyFn (pointTyped (hx.wk _) (hu.wk _) .here))
theorem moveTyped (hu : Judges Γ u x) (ht : Judges Γ t I)
    (hz : Judges Γ z (.two .app (branch x a u) (coordinates t hi))) :
    Judges Γ (move x a u t z) (.two .app (branch x a u) (coordinates hi hi)) :=
  Display.carryTyped (shapeTyped Γ) (branchTyped hx ha hu) (coordinatesTyped ht (.basic .hi))
    hz (coordinatesTyped (.basic .hi) (.basic .hi)) (topWitnessTyped ht)
theorem shiftAtTyped (hu : Judges Γ u x) (ht : Judges Γ t I) :
    Judges Γ (shiftAt x a u t) ((Expr.two .app (branch x a u) (coordinates t hi)).fn
      (.two .app (branch x a u) (coordinates hi hi))) := by
  have h := (branchTyped hx ha hu).applyFn (coordinatesTyped ht (.basic .hi))
  have z := Judges.here (Γ:=Γ) (a:=Expr.two .app (branch x a u) (coordinates t hi))
  rw [Expr.wk,wkBranch,wkCoordinates] at z
  rw [Expr.fn,Expr.wk,wkBranch,wkCoordinates]
  exact .lam h (moveTyped (hx.wk _) (wkFamily ha _) (hu.wk _) (ht.wk _) z)
theorem shiftOn (hz : Judges Γ z (Product x)) :
    Judges Γ (shiftAt x a (.one .fst z) (.one .snd z))
      ((Expr.two .app (highRow x a) z).fn (.two .app (pulled x (a₂ x a)) z)) :=
  (shiftAtTyped hx ha hz.fst hz.snd).conv (((highRowTyped hx ha).applyFn hz).fn
    ((pulledTyped hx (a₂Typed hx ha)).applyFn hz))
    (.bind (shiftDomain _ _ _).symm (convWk (shiftTarget _ _ _).symm))

theorem shiftTyped : Judges Γ (shift x a) (Map (Product x) (highRow x a) (pulled x (a₂ x a))) := by
  rw [Map,Display.eval,Display.eval,wkHigh,wkLast]
  exact .lam (productTyped hx) (shiftOn (hx.wk _) (wkFamily ha _) (fstPoint Γ x))

end RSTT.FlatParameters.Derivation.Triangle39
