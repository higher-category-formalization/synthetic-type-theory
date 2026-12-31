import FlatParameters.Edge38Labels

/-! Compare the two triangles over the map to unlabelled records. -/
namespace RSTT.FlatParameters.Derivation.Edge38
open TT Diagram38
set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

def rows (x : Expr) := after (input x) (forget x) (Diagram38.map x)
def overall (x : Expr) := FlatParameters.post x TT.cat.power Edge38.read
theorem sub_rows (s : Sub) (x : Expr) : sub s (rows x) = rows (sub s x) := by
  rw [rows,sub_after,sub_input,sub_forget,Diagram38.sub_map]; rfl
theorem sub_overall (s : Sub) (x : Expr) : sub s (overall x) = overall (sub s x) := by
  rw [overall,sub_post,constSub _ (edgesTyped .empty),constSub _ (readTyped .empty)]; rfl
theorem wk_rows (x : Expr) : (rows x).wk 0 = rows (x.wk 0) := by
  rw [wk_subst,sub_rows,← wk_subst]
theorem wk_overall (x : Expr) : (overall x).wk 0 = overall (x.wk 0) := by
  rw [wk_subst,sub_overall,← wk_subst]
theorem wk_uncur (x : Expr) : (uncurry x).wk 0 = uncurry (x.wk 0) := by
  rw [wk_subst,sub_uncurry,← wk_subst]

variable {Γ : Env} {x m : Expr} (hx : Judges Γ x (.univ 1))
include hx
theorem rowsTyped : Judges Γ (rows x) ((input x).fn (x.fn arrowType)) :=
  (inputTyped hx).after (forgetTyped hx) (Diagram38.mapTyped hx)
theorem overallTyped : Judges Γ (overall x) ((x.fn TT.cat.power).fn (x.fn arrowType)) :=
  hx.post (edgesTyped _) (readTyped _)
theorem firstTriangle :
    ∃ p, Judges Γ p (Specified.commutes (input x) (rows x) (forget x) (Diagram38.map x)) := by
  have h := (rowsTyped hx).wkFn (input x)
  have l := (forgetTyped hx).wkFn (input x)
  have r := (Diagram38.mapTyped hx).wkFn (input x)
  have t := l.applyFn (r.applyFn .here)
  have u := h.applyFn .here
  refine ⟨_,.lam (inputTyped hx) ((Judges.refl t).conv (.ident ((hx.fn (arrowTypeTyped _)).wk _) t u) ?_)⟩
  rw [Display.eval,rows,wk_after]
  exact .two (.refl _) (afterBeta _ _ _ _).symm

theorem secondAt (hm : Judges Γ m (x.fn TT.cat.power)) :
    ∃ p, Judges Γ p (.two .ident (twice (rows x) (uncurry x) m) (.two .app (overall x) m)) := by
  obtain ⟨_,h⟩ := compareAt hx hm
  have t := (rowsTyped hx).applyFn ((uncurryTyped hx).applyFn hm)
  have u := (overallTyped hx).applyFn hm
  have c : Conv (twice (rows x) (uncurry x) m) (image x m) :=
    .trans (afterBeta _ _ _ _) .beta
  exact ⟨_,h.conv (.ident (hx.fn (arrowTypeTyped Γ)) t u)
    (.two ((forwardBeta _ _).trans c.symm) (.refl _))⟩

theorem secondTriangle :
    ∃ p, Judges Γ p (Specified.commutes (x.fn TT.cat.power) (overall x) (rows x) (uncurry x)) := by
  let t := x.fn TT.cat.power
  have v := Judges.here (Γ:=Γ) (a:=x.fn TT.cat.power)
  rw [wk_fn,wk_edges] at v
  obtain ⟨p,h⟩ := secondAt (hx.wk t) v
  refine ⟨.bind .lam t p,?_⟩
  rw [Specified.commutes,Display.eval,wk_rows,wk_overall,wk_uncur]
  exact .lam (hx.fn (edgesTyped Γ)) h
end RSTT.FlatParameters.Derivation.Edge38
