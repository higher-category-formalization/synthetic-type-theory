import FlatParameters.Diagram38SameMotive

/-! Lemma 31 removes the choice of lifts from the resulting arrow diagram. -/
namespace RSTT.FlatParameters.Derivation.Diagram38
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Glue36
open Glue36.Applied (args)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Change
variable {Γ : Env} {x a d w z h e v : Expr}

theorem congr (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a (base x))
    (hw : Judges Γ w (fiber x a)) (hz : Judges Γ z (fiber x a))
    (he : Judges Γ e (.two .ident w z)) :
    Judges Γ (.two .ap (choose x a) e) (.two .ident (decode x a w) (decode x a z)) :=
  (Judges.ap (chooseTyped hx ha) hw hz he).conv
    (.ident (hx.fn (arrowTypeTyped Γ)) (decodeTyped hx ha hw) (decodeTyped hx ha hz))
    (.two (compute x a w) (compute x a z))

theorem initial (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a (base x))
    (hw : Judges Γ w (fiber x a)) (hh : Judges Γ h (Test.prop (fiber x a))) :
    ∃ k, Judges Γ k (goal x (decode x a w) a) := by
  let y := fiber x a
  have n := hw.wk y
  have t := hh.wk y
  rw [wkFiber] at n
  rw [Test.wk_prop,wkFiber] at t
  have e := Test.applyProp t n (current Γ x a)
  have g := congr (hx.wk y) (familyWk ha y) n (current Γ x a) e
  have p : (decode x a w).wk 0 = decode (x.wk 0) (a.wk 0) (w.wk 0) := by
    simp only [wk_subst,sub_decode]
  unfold goal
  rw [p]
  exact ⟨_,.lam (sort hx ha) g⟩

theorem apply {d t : Expr} (ht : Judges Γ t (goal x d a)) (hw : Judges Γ w (fiber x a)) :
    Judges Γ (.two .app t w) (.two .ident d (decode x a w)) := by
  have k := ht.app hw
  rw [Expr.subst,Expr.sub_wk,order] at k
  exact k
end Change
variable {Γ : Env} {x a a' r v w w' e u : Expr}

theorem sameDecode (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0))) (hb : Judges Γ a' ((Product x).fn (.univ 0)))
    (hr : Judges Γ r (Categories.pointRezk (Product x) a))
    (hv : Judges Γ v (Triangle.inner (Product x) a))
    (hw : Judges Γ w (Categories.coherent (Product x) a)) (hz : Judges Γ w' (Categories.coherent (Product x) a'))
    (he : Judges Γ e (.two .ident a a')) :
    ∃ p, Judges Γ p (.two .ident (decode x a w) (decode x a' w')) := by
  have k := Realization.lemma31Large (productTyped hx) ha hr hv
  obtain ⟨b,t⟩ := Change.initial hx ha hw k
  have motive := Change.motiveTyped hx (decodeTyped hx ha hw)
  have h := Judges.transport (d:=b) ((productTyped hx).fn (.typeU 0)) ha motive
    (by rw [Change.applyGoal]; exact t) hb he
  rw [Change.applyGoal] at h
  exact ⟨_,Change.apply h hz⟩

theorem sameDecodeOfFour (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0))) (hb : Judges Γ a' ((Product x).fn (.univ 0)))
    (hu : Judges Γ u (Categories.four (Product x) a))
    (hw : Judges Γ w (Categories.coherent (Product x) a)) (hz : Judges Γ w' (Categories.coherent (Product x) a'))
    (he : Judges Γ e (.two .ident a a')) :
    ∃ p, Judges Γ p (.two .ident (decode x a w) (decode x a' w')) := by
  have t := Categories.tailTyped hu
  have inner := Triangle.promoteTyped (productTyped hx) ha (Categories.tailTyped t).fst
  exact sameDecode hx ha hb t.fst inner hw hz he
end RSTT.FlatParameters.Derivation.Diagram38
