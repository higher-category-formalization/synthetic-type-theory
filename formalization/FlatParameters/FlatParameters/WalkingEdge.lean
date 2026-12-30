import FlatParameters.CubeCriterion
import TriangulatedSyntax.Shapes
import FlatParameters.Closed

/-! Restriction along an edge r : I → W, with an explicit specialization
to the common edge of the two triangles in the walking isomorphism. -/
namespace RSTT.FlatParameters.Walking
open TT Detection
variable {Γ : Env} {w c d r α x i : Expr}

namespace Shape
open TT.Form
def firstEdge := compose Form.I (inl edge01 edge12) edge01
def secondEdge := compose Form.I (inl longL collapse) firstEdge
def middle := compose Form.I (inl longR' collapse) secondEdge

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem middleTyped : Has [] (middle 0) (arr Form.I walking 0) := checked 160 rfl
end Shape

def object := TT.walking 0
def edge := Shape.middle 0
theorem objectTyped (Γ : Env) : Judges Γ object (.univ 0) := RSTT.FlatParameters.closed TT.walking_typed Γ

theorem edgeTyped (Γ : Env) : Judges Γ edge (I.fn object) := by
  have k := RSTT.FlatParameters.closed Shape.middleTyped Γ
  have e : object.wk 0 = object := Expr.constant_wk TT.walking_typed.scope _
  rw [Expr.fn,e]
  exact k

def restrict (w d r : Expr) := pre I w d r
def inv (w d r α : Expr) := fiber (w.fn d) (restrict w d r) α
def component (c α : Expr) := Expr.bind .lam c (row (α.wk 0) (.var 0))
def components (w c d r α : Expr) :=
  Transpose.lifts c (w.fn d) (restrict w d r) (component c α)
def flatComponents (w c d r α : Expr) :=
  localLifts (w.fn d) c (restrict w d r) (component c α)
def total (w c d r α : Expr) := inv w (c.fn d) r α

theorem sub_row (s : Sub) (α x : Expr) :
    sub s (row α x) = row (sub s α) (sub s x) := by
  simp only [row,evaluate,sub,sub_wk]; rfl

theorem sub_component (s : Sub) (c α : Expr) :
    sub s (component c α) = component (sub s c) (sub s α) := by
  simp only [component,sub,sub_row,sub_wk]; rfl

theorem sub_restrict (s : Sub) (w d r : Expr) :
    sub s (restrict w d r) = restrict (sub s w) (sub s d) (sub s r) := by
  simp only [restrict,sub_pre,I,sub]

theorem sub_inv (s : Sub) (w d r α : Expr) :
    sub s (inv w d r α) = inv (sub s w) (sub s d) (sub s r) (sub s α) := by
  simp only [inv,sub_fiber,sub_fn,sub_restrict]

theorem wk_inv (w d r α : Expr) :
    (inv w d r α).wk 0 = inv (w.wk 0) (d.wk 0) (r.wk 0) (α.wk 0) := by
  simp only [wk_subst,sub_inv]

theorem wk_restrict (w d r : Expr) :
    (restrict w d r).wk 0 = restrict (w.wk 0) (d.wk 0) (r.wk 0) := by
  simp only [wk_subst,sub_restrict]

theorem wk_components (w c d r α : Expr) :
    (components w c d r α).wk 0 =
      components (w.wk 0) (c.wk 0) (d.wk 0) (r.wk 0) (α.wk 0) := by
  simp only [wk_subst,components,Transpose.sub_lifts,sub_fn,sub_restrict,sub_component]

theorem wk_component (c α : Expr) :
    (component c α).wk 0 = component (c.wk 0) (α.wk 0) := by
  simp only [wk_subst,sub_component]

theorem wk_total (w c d r α : Expr) :
    (total w c d r α).wk 0 =
      total (w.wk 0) (c.wk 0) (d.wk 0) (r.wk 0) (α.wk 0) := by
  rw [total,wk_inv,wk_fn]; rfl

theorem componentBeta (c α x : Expr) :
    Conv (.two .app (component c α) x) (row α x) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_row,sub_replace,Expr.sub_wk]; exact .refl _

theorem restrictAt (w d r g i : Expr) :
    Conv (evaluate (restrict w d r) g i) (.two .app g (.two .app r i)) :=
  .trans (.two (preBeta _ _ _ _ _) (.refl _)) (afterBeta _ _ _ _)

theorem wkArrow (hα : Judges Γ α (c.fn d).power) (v : Expr) :
    Judges (Γ.bind v) (α.wk 0) ((c.wk 0).fn (d.wk 0)).power := by
  have k := wkPower hα v
  rw [wk_fn] at k; exact k

theorem rowAt (hα : Judges Γ α (c.fn d).power) (hx : Judges Γ x c) :
    Judges Γ (row α x) d.power :=
  .lam (.basic .interval) (((wkArrow hα I).applyFn .here).applyFn (hx.wk I))

theorem componentTyped (hc : Judges Γ c (.univ 0)) (hα : Judges Γ α (c.fn d).power) :
    Judges Γ (component c α) (c.fn d.power) := by
  rw [Expr.fn,wk_power]
  exact .lam hc (rowAt (wkArrow hα c) (Judges.here (a:=c)))

theorem restrictTyped (hw : Judges Γ w (.univ 0)) (hd : Judges Γ d (.univ 0))
    (hr : Judges Γ r (I.fn w)) : Judges Γ (restrict w d r) ((w.fn d).fn d.power) :=
  (Judges.basic .interval).pre hw hd hr

end RSTT.FlatParameters.Walking
