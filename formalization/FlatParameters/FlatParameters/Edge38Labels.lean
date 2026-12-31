import FlatParameters.Edge38Forward
import FlatParameters.Edge38Pairs
import FlatParameters.MarkedNames

/-! The names of the two endpoints and the preservation witness form
a proposition. This property is needed at arbitrary bases. -/
namespace RSTT.FlatParameters.Derivation.Edge38
open TT Diagram38
set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

def forget (x : Expr) := Expr.bind .lam (Diagram38.target x) (.one .fst (.var 0))
def labels (x : Expr) := Expr.bind .lam (x.fn arrowType) (data (x.wk 0) (.var 0))
theorem sub_forget (s : Sub) (x : Expr) : sub s (forget x) = forget (sub s x) := by
  rw [forget,sub,Diagram38.sub_target]; rfl
theorem sub_labels (s : Sub) (x : Expr) : sub s (labels x) = labels (sub s x) := by
  simp only [labels,sub,sub_fn,sub_data,sub_wk,constSub _ (arrowTypeTyped .empty)]
  rfl
theorem labelsBeta (x r : Expr) : Conv (.two .app (labels x) r) (data x r) :=
  .trans .beta (by rw [dataAt]; exact .refl _)
theorem totalConv (x : Expr) : Conv (Display.total (x.fn arrowType) (labels x)) (Diagram38.target x) := by
  rw [Display.total,Display.eval,wk_subst,sub_labels,← wk_subst]
  exact .bind (.refl _) (labelsBeta _ _)

variable {Γ : Env} {x r : Expr} (hx : Judges Γ x (.univ 1))
include hx

theorem forgetTyped : Judges Γ (forget x) ((Diagram38.target x).fn (x.fn arrowType)) :=
  .lam (Diagram38.targetTyped hx) (Judges.here (Γ:=Γ) (a:=Diagram38.target x)).fst
theorem labelsTyped : Judges Γ (labels x) ((x.fn arrowType).fn (.univ 1)) := by
  have u := Judges.here (Γ:=Γ) (a:=x.fn arrowType)
  rw [wk_fn,wk_arrow] at u
  exact .lam (hx.fn (arrowTypeTyped Γ)) (dataTyped (hx.wk _) u)

theorem unique (hr : Judges Γ r (x.fn arrowType)) :
    ∃ t, Judges Γ t (Test.prop (fiber (Diagram38.target x) (forget x) r)) := by
  have a := hx.fn (arrowTypeTyped Γ)
  have u := MarkedNames.uniqueTyped (by decide) hx (Diagram38.sourceTyped hx hr) (Diagram38.destTyped hx hr) (Diagram38.arrowTyped hx hr)
  have p := labelsTyped hx
  have q := Display.pointComparisonTyped a p hr
  have d := dataTyped hx hr
  have z := fiberTyped (Diagram38.targetTyped hx) a (forgetTyped hx) hr
  have k := totalConv x
  have j : Conv (Display.over (x.fn arrowType) (labels x) r) (fiber (Diagram38.target x) (forget x) r) :=
    .bind k (.two (.two (convWk (.bind k (.refl _))) (.refl _)) (.refl _))
  have h := q.conv (equivTyped d z) (equivCongr (labelsBeta x r) j)
  exact ⟨_,Test.pullTyped z d (Equiv.symmTyped d z h) u⟩

end RSTT.FlatParameters.Derivation.Edge38
