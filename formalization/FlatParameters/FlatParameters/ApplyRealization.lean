import FlatParameters.ReindexTests

/-! Abstract the fiberwise argument as a rule reusable for any line. -/
namespace RSTT.FlatParameters.Realization
open TT Derivation LocalSelection
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000
variable {Γ : Env} {x h u p r v : Expr}

def target (a : Expr) :=
  (Display.sections I Categories.rezk a).fn
    ((Display.sections I segalCode a).fn (.two .app LocalSelection.obligation a))
def lineCriterion := Expr.bind .pi edge (target (.var 0))

theorem targetTyped (hu : Judges Γ u edge) : Judges Γ (target u) U :=
  (Display.sectionsTyped (.basic .interval) (Categories.rezkTyped Γ) hu).fn
    ((Display.sectionsTyped (.basic .interval) (codeTyped Γ) hu).fn
      ((LocalSelection.obligationTyped Γ).applyFn hu))

theorem lineBeta : Conv (conditional compared) lineCriterion :=
  ((conversion _ _ 100).get (by decide +kernel)).down

theorem weaken (hu : Judges .empty u p) (Γ : Env) : Judges Γ u p := by
  have w : RenOK .empty Γ id := by
    intro i a ρ h
    exact False.elim (Nat.not_lt_zero i h.2.choose)
  simpa only [rename_id] using hu.ren w

theorem rule (hu : Judges (context .empty) u needed) (Γ : Env) :
    Judges Γ (lambda (compare u)) lineCriterion :=
  (weaken (obligation hu) Γ).conv (.pi (edgeTyped Γ) (targetTyped (Judges.here (a:=edge)))) lineBeta

theorem sub_target (s : Sub) (x : Expr) : sub s (target x) = target (sub s x) := by
  simp only [target,sub_fn,sub,Display.sub_sections,constSub _ (Categories.rezkTyped .empty),
    constSub _ (codeTyped .empty),constSub _ (obligationTyped .empty), I]

theorem atLine (hu : Judges (context .empty) u needed) (hx : Judges Γ x edge) :
    Judges Γ (.two .app (lambda (compare u)) x) (target x) := by
  have k := (rule hu Γ).app hx
  rw [← sub_replace,sub_target] at k
  exact k

def forLine (u x h r v p : Expr) := evaluate
  (.two .app (lambda (compare u)) (lineFamily x h p)) (onLine r p) (onLine (inferAt x v) p)

theorem forLineTyped (hu : Judges (context .empty) u needed)
    {level : Nat} (hx : Judges Γ x (.univ level)) (hh : Judges Γ h (x.fn U))
    (hr : Judges Γ r (Categories.pointRezk x h))
    (hv : Judges Γ v (Triangle.inner x h)) (hp : Judges Γ p x.power) :
    Judges Γ (forLine u x h r v p)
      (.two .app LocalSelection.obligation (lineFamily x h p)) := by
  have k := atLine hu ((powerAction hx hh).applyFn hp)
  have a := onLineTyped hx hh (Categories.rezkTyped Γ) hr hp
  have b := onLineTyped hx hh (codeTyped Γ) (inferTyped hx hh hv) hp
  exact (k.applyFn a).applyFn b

end RSTT.FlatParameters.Realization
