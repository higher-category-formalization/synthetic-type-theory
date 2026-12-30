import FlatParameters.GlueLiftSpecialize
import FlatParameters.GlueLiftGraph

/-! Feed the actual local selections on the two input families into
the gluing. Uniqueness is derived from the Rezk and inner tests of
the target, with its source path retained. -/
namespace RSTT.FlatParameters.Derivation.GlueLift
open TT RelativeGluing
open Promotion.DiagramTest (P)
set_option maxRecDepth 31000
set_option maxHeartbeats 4600000

def graphBody (k : Form → Form → Form → Form → Form) :=
  k (Form.free 0) (Form.free 1) (Form.free 2) (Form.free 3) 4
def preservesBody := graphBody (markMap Form.I P)
def selectedBody := graphBody (decoratedOn Form.I Form.lo P)

def Preserves (x f g h : Expr) := sub (atFamily x f g h) preservesBody
def Selected (x f g h : Expr) := sub (atFamily x f g h) selectedBody

def premise (x f g : Expr) (a z : Expr) :=
  (Categories.pointSimp x f).fn ((Categories.pointSimp x g).fn
    ((Categories.coherent x f).fn ((Categories.coherent x g).fn
      ((LocalSelection.compareLines x g).fn (a.fn z)))))
def lineBody := premise (.var 3) (.var 2) (.var 1) preservesBody selectedBody

theorem sub_premise (s : Sub) (x f g a z : Expr) :
    sub s (premise x f g a z) =
      premise (sub s x) (sub s f) (sub s g) (sub s a) (sub s z) := by
  simp only [premise,sub_fn,Categories.pointSimp,Categories.coherent,Transpose.tested,
    LocalSelection.compareLines,Display.sub_sections,Transpose.sub_cubes,Transpose.sub_act,
    sub_powMap,Expr.power,sub,constSub _ (Categories.simplicialTyped .empty),
    constSub _ (Categories.liftsTyped .empty),constSub _ (LocalSelection.obligationTyped .empty)]

variable {Γ : Env} {x f g h v u w t : Expr} {n : Nat}

theorem atOpen {k : Expr} (hk : Judges Γ k (closedRule n 0))
    (hx : Judges Γ x (.univ n)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g)) :
    Judges Γ (evaluate (evaluate k x f) g h) (premise x f g (Preserves x f g h)
      (Selected x f g h)) := by
  have a : Judges Γ k (arrows n lineBody) := hk
  have j := applyGraph a hx hf hg hh
  rw [lineBody,sub_premise,sub,sub,sub,atBase,atSource,atTarget] at j
  exact j

theorem withTriangle {j r : Expr} (hl : Every .empty (liftLines n 0) (lineType n 0))
    (hc : Judges Γ v (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ n)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Categories.pointSimp x f)) (hw : Judges Γ w (Tests x g))
    (hj : Judges Γ j (Categories.coherent x f)) (hr : Judges Γ r (Categories.coherent x g))
    (ht : Judges Γ t (Preserves x f g h)) :
    ∃ z, Judges Γ z (Selected x f g h) := by
  have a := atOpen (selectionTyped hl hc) hx hf hg hh
  have k := Categories.tailTyped hw
  have s := ((a.applyFn hu).applyFn hw.fst).applyFn hj
  have p := Realization.allLinesTyped (Realization.inverseDataTyped .empty) hx hg k.fst
    (Categories.tailTyped k)
  exact ⟨_, ((s.applyFn hr).applyFn p).applyFn ht⟩

theorem openSelection (hc : Judges Γ v (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Categories.four x f)) (hw : Judges Γ w (Categories.four x g))
    (ht : Judges Γ t (Preserves x f g h)) :
    ∃ z, Judges Γ z (Selected x f g h) := by
  obtain ⟨_,a⟩ := forgetLifts hx hg hw
  exact withTriangle linesLarge hc hx hf hg hh hu.fst a
    (Categories.tailTyped (Categories.tailTyped (Categories.tailTyped hu)))
    (Categories.tailTyped (Categories.tailTyped (Categories.tailTyped hw))) ht

end RSTT.FlatParameters.Derivation.GlueLift
