import FlatParameters.MarkedTemplate

/-! Use the actual simplex tests and family data as the arguments of the line rule. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines decoratedOn projections ordinate bindTests markMap)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
set_option maxRecDepth 32000
set_option maxHeartbeats 5900000

open Transpose (add)
open RelativeGluing (Map Product Glue Tests productTyped glueTyped)
open GlueLift (Selected Preserves)
open Promotion.DiagramTest (P pTyped)
variable {Γ : Env} {x f g h sf sg z l p u : Expr}
theorem assignLift (hl : Judges Γ l (liftRule 0))
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hs : Judges Γ sf (Categories.pointSimp x f)) (ht : Judges Γ sg (Categories.pointSimp x g))
    (hz : Judges Γ z (Selected x f g h)) :
    SubOK Variables.liftScope.env Γ (feeds Categories.lifts l x f g h sf sg z) := by
  unfold Variables.liftScope Variables.scope feeds
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ z (sub (setInputs Categories.lifts l x f g h sf sg) inputSelection)
    rw [choice]
    exact hz)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact ht)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hs)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hh)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hg)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hf)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hx)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hl)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Categories.liftsTyped Γ)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Categories.simplicialTyped Γ)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact pTyped Γ)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .lo)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .interval)
  intro i t ρ e
  cases e.1


def liftedTemplate (l : Expr) := add (setInputs l (.var 6) (.var 3) (.var 2) (.var 1) (.var 0)
  (.var 5) (.var 4)) (.var 7)
theorem coherentEq : sub (liftedTemplate Categories.lifts) (Variables.conclusion 13) =
    Categories.coherent (Product (.var 3)) (Glue (.var 3) (.var 2) (.var 1) (.var 0)) := by
  decide +kernel
theorem comparisonEq : sub (liftedTemplate LocalSelection.obligation) (Variables.conclusion 13) =
    LocalSelection.compareLines (Product (.var 3)) (Glue (.var 3) (.var 2) (.var 1) (.var 0)) := by
  decide +kernel
theorem conclusionSub (a : Expr) (ha : ∀ s, sub s a = a) (l x f g h sf sg z : Expr) :
    sub (feeds a l x f g h sf sg z) (Variables.conclusion 13) =
      sub (clients z l x f g h sf sg) (sub (liftedTemplate a) (Variables.conclusion 13)) := by
  rw [sub_sub]
  apply subAgree _ _ _ 13 (by decide +kernel)
  intro k h'
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => first | rfl | exact (ha _).symm
  | n+13 => omega

theorem coherentOpen (hl : Judges Γ l (liftRule 0))
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hs : Judges Γ sf (Categories.pointSimp x f)) (ht : Judges Γ sg (Categories.pointSimp x g))
    (hz : Judges Γ z (Selected x f g h)) :
    ∃ k, Judges Γ k (Categories.coherent (Product x) (Glue x f g h)) := by
  have e := fromOpen (σ:=Variables.liftScope) (assignLift hl hx hf hg hh hs ht hz) Variables.liftOK
  rw [conclusionSub _ (fun s => constSub s (Categories.liftsTyped .empty)),coherentEq] at e
  simp only [Categories.coherent,Transpose.tested,Display.sub_sections,Transpose.sub_cubes,
    Transpose.sub_act,RelativeGluing.sub_Product,RelativeGluing.sub_Glue,sub,
    constSub _ (Categories.liftsTyped .empty)] at e
  exact ⟨_,e⟩

end RSTT.FlatParameters.Derivation.MarkedRows
