import FlatParameters.Edge38Recover
import FlatParameters.Edge38Uncurry

/-! The first projection of the classified uncurried cylinder is
postcomposition by the operation that reads an edge of Cat. -/
namespace RSTT.FlatParameters.Derivation.Edge38
open TT Diagram38
set_option maxRecDepth 33000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 1300

def image (x m : Expr) :=
  Expr.one .fst (.two .app (Diagram38.map x) (.two .app (uncurry x) m))
def forward (x : Expr) := Expr.bind .lam (x.fn TT.cat.power) (image (x.wk 0) (.var 0))
theorem sub_image (s : Sub) (x m : Expr) :
    sub s (image x m) = image (sub s x) (sub s m) := by
  simp only [image,sub,sub_map,sub_uncurry]
theorem sub_forward (s : Sub) (x : Expr) :
    sub s (forward x) = forward (sub s x) := by
  simp only [forward,sub,sub_fn,sub_image,sub_wk,constSub _ (edgesTyped .empty)]
  rfl
theorem wk_image (x m : Expr) : (image x m).wk 0 = image (x.wk 0) (m.wk 0) := by
  simp only [wk_subst,sub_image]
theorem wk_forward (x : Expr) : (forward x).wk 0 = forward (x.wk 0) := by
  simp only [wk_subst,Edge38.sub_forward]
theorem wk_read : Edge38.read.wk 0 = Edge38.read := Expr.closed_wk _ 0 (readTyped .empty).scope
theorem wk_edges : TT.cat.power.wk 0 = TT.cat.power := Expr.closed_wk _ 0 (edgesTyped .empty).scope
theorem wk_arrow : arrowType.wk 0 = arrowType := Expr.closed_wk _ 0 (arrowTypeTyped .empty).scope

theorem forwardBeta (x m : Expr) : Conv (.two .app (forward x) m) (image x m) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub_image,sub_replace,Expr.sub_wk]
  exact .refl _

variable {Γ : Env} {x m z : Expr}
variable (hx : Judges Γ x (.univ 1))
include hx

theorem imageTyped (hm : Judges Γ m (x.fn TT.cat.power)) :
    Judges Γ (image x m) (x.fn arrowType) :=
  recordOf ((Diagram38.mapTyped hx).applyFn ((uncurryTyped hx).applyFn hm))

theorem forwardTyped :
    Judges Γ (forward x) ((x.fn TT.cat.power).fn (x.fn arrowType)) := by
  have m := Judges.here (Γ:=Γ) (a:=x.fn TT.cat.power)
  rw [wk_fn,wk_edges] at m
  rw [Expr.fn,wk_fn,wk_arrow]
  exact .lam (hx.fn (edgesTyped Γ)) (imageTyped (hx.wk _) m)

theorem lineEq (hm : Judges Γ m (x.fn TT.cat.power)) (hz : Judges Γ z x) :
    ∃ p, Judges Γ p (.two .ident (line x (.two .app (uncurry x) m) z) (.two .app m z)) := by
  have u := lineTyped hx ((uncurryTyped hx).applyFn hm) hz
  have v := hm.applyFn hz
  exact ⟨_,(Judges.piEta v).conv (.ident (edgesTyped _) u v)
    (.two (Cylinder.lineEta _ _ _ _).symm (.refl _))⟩

theorem atPoint (hm : Judges Γ m (x.fn TT.cat.power)) (hz : Judges Γ z x) :
    ∃ p, Judges Γ p (.two .ident (.two .app (image x m) z)
      (.two .app (after x Edge38.read m) z)) := by
  obtain ⟨_,q⟩ := lineEq hx hm hz
  have u := lineTyped hx ((uncurryTyped hx).applyFn hm) hz
  have v := hm.applyFn hz
  have t := (imageTyped hx hm).applyFn hz
  have s := (hx.after (readTyped Γ) hm).applyFn hz
  exact ⟨_,((readTyped Γ).ap u v q).conv (.ident (arrowTypeTyped _) t s)
    (.two (recover _ _ _).symm (afterBeta _ _ _ _).symm)⟩

theorem pointwise (hm : Judges Γ m (x.fn TT.cat.power)) :
    ∃ p, Judges Γ p (.two .ident (image x m) (after x Edge38.read m)) := by
  have h := hm.wkFn x
  rw [wk_edges] at h
  obtain ⟨p,u⟩ := atPoint (hx.wk x) h (Judges.here (Γ:=Γ) (a:=x))
  have v : Judges Γ (.bind .lam x p) (Ext.hom x (image x m) (after x Edge38.read m)) := by
    rw [Ext.hom,wk_image,wk_after,wk_read]
    exact .lam hx u
  exact ⟨_,Ext.bodyTyped hx ((arrowTypeTyped Γ).wk x)
    (imageTyped hx hm) (hx.after (readTyped _) hm) v⟩

theorem compareAt (hm : Judges Γ m (x.fn TT.cat.power)) :
    ∃ p, Judges Γ p (.two .ident (.two .app (forward x) m)
      (.two .app (FlatParameters.post x TT.cat.power Edge38.read) m)) := by
  obtain ⟨_,q⟩ := pointwise hx hm
  have k := (forwardTyped hx).applyFn hm
  have l := (hx.post (edgesTyped Γ) (readTyped Γ)).applyFn hm
  exact ⟨_,q.conv (.ident (hx.fn (arrowTypeTyped Γ)) k l)
    (.two (Edge38.forwardBeta _ _).symm (postBeta _ _ _ _).symm)⟩

theorem forwardEq :
    ∃ p, Judges Γ p (.two .ident (forward x) (FlatParameters.post x TT.cat.power Edge38.read)) := by
  let a := x.fn TT.cat.power
  have h := Judges.here (Γ:=Γ) (a:=x.fn TT.cat.power)
  rw [wk_fn,wk_edges] at h
  obtain ⟨p,u⟩ := compareAt (hx.wk a) h
  have v : Judges Γ (.bind .lam a p)
      (Ext.hom a (forward x) (FlatParameters.post x TT.cat.power Edge38.read)) := by
    rw [Ext.hom,Edge38.wk_forward,wk_subst (FlatParameters.post _ _ _),sub_post,
      constSub _ (edgesTyped .empty),constSub _ (readTyped .empty),← wk_subst]
    exact .lam (hx.fn (edgesTyped Γ)) u
  exact ⟨_,Ext.bodyTyped (hx.fn (edgesTyped Γ)) ((hx.fn (arrowTypeTyped Γ)).wk a)
    (forwardTyped hx) (hx.post (edgesTyped Γ) (readTyped Γ)) v⟩

end RSTT.FlatParameters.Derivation.Edge38
