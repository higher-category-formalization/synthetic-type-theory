import FlatParameters.Preserved38Read

/-! The action on edge records compares the two endpoint images of
every line in the actual fixed-endpoint hom type. The proof uses
the forward cylinder comparison over the type of all edges. -/
namespace RSTT.FlatParameters.Derivation.Preserved38
open TT
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Universal
open Fiber38 (fixed actionOp)
open MarkedRows (bodyBeta)
open RelativeGluing (Map)
variable {Γ : Env} {a b q j : Expr}

theorem rowTyped (hq : Judges Γ q (fixed a b).power) :
    Judges (Γ.bind I) (row q) TT.cat.power := by
  have t := hq.wkFn I
  rw [Fiber38.wk_fixed] at t
  exact (t.applyFn (.here (Γ:=Γ) (a:=I))).fst

theorem familyTyped (hq : Judges Γ q (fixed a b).power) :
    Judges Γ (edges q) TT.cat.power.power := by
  rw [Expr.power,Expr.fn,Edge38.wk_edges]
  exact .lam (.basic .interval) (rowTyped hq)

theorem sideTyped (hq : Judges Γ q (fixed a b).power) (hj : Judges Γ j I) :
    Judges Γ (side q j) TT.cat.power := by
  rw [Expr.power,Expr.fn,Expr.closed_wk _ 0 (Categories.categoryTyped .empty).scope]
  exact .lam (.basic .interval) ((rowTyped hq).applyFn (hj.wk _))

theorem sideBeta (q j : Expr) :
    Conv (Display.eval (after I TT.objects (side q j))) (Edge38.atEnd (row q) (j.wk 0)) := by
  unfold after
  rw [Expr.closed_wk TT.objects 0 (Categories.objectsTyped .empty).scope]
  exact .trans (bodyBeta _ _) (.two (.refl _) (bodyBeta _ _))

theorem mapTyped (hq : Judges Γ q (fixed a b).power) :
    Judges Γ (line q actionOp) (Map I (after I TT.objects (source q)) (after I TT.objects (target q))) := by
  have i := Judges.basic (g:=Γ) .interval
  have d := Categories.objectsTyped Γ
  have x := Display.evalTyped (i.after d (sideTyped hq (.basic .lo)))
  have y := Display.evalTyped (i.after d (sideTyped hq (.basic .hi)))
  have f := (Fiber38.actionTyped (Γ.bind I)).app (rowTyped hq)
  rw [← sub_replace,Fiber38.Apply.sub_arrows,sub_replace,Expr.sub_wk] at f
  rw [line,Expr.closed_wk _ 0 (Fiber38.actionTyped .empty).scope]
  exact .lam i (f.conv (x.fn y) (.bind (sideBeta q lo).symm (convWk (sideBeta q hi).symm)))

theorem keepsRead (hq : Judges Γ q (fixed a b).power) :
    ∃ k, Judges Γ k (keeps TT.objects actionOp q) := by
  obtain ⟨_,h⟩ := reindex (familyTyped hq)
  have i := Judges.basic (g:=Γ) .interval
  have d := Categories.objectsTyped Γ
  have k := IteratedGlue.preservesTyped i (i.after d (sideTyped hq (.basic .lo)))
    (i.after d (sideTyped hq (.basic .hi))) (mapTyped hq)
  exact ⟨_,h.conv k (IteratedGlue.preservesCongr I (sourceConv q) (targetConv q) (lineConv q))⟩

end Universal

theorem images : Fiber38.ImageCondition := by
  intro Γ a b q ha hb hq
  obtain ⟨_,k⟩ := Universal.keepsRead hq
  exact ⟨_,Preserved38.compare (Fiber38.actionTyped Γ) ha hb hq k⟩

end RSTT.FlatParameters.Derivation.Preserved38
