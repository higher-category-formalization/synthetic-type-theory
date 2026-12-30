import OpenReedy.Equations
import Foundation.RSTT.Simplicial.Covariant.DependentDiagonal
import Foundation.RSTT.Simplicial.Covariant.Naturality

/-!
# Paths between the transported sections

Read the actual proofs of the unit and composition laws as sections of
the chosen vertical path display. No equality of the two endpoints in
Lean is imposed.
-/
namespace RSTT.Simplicial.Split.FreeSegal.PathTransfer
open Ordinary Transfer Transfer.Double Families Geometry Open Segal
open Classifying Descent Descent.Coordinates
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {L : Profile} (M : Open.Model.{u} L) {n m : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m} (w : WFContext B Γ)
  {A : Ty sig n m} {a b x y z f g h k u : Tm sig n m}

abbrev ty (d : IsType B Γ A) := M.typeAt (family w d)

theorem atType (d : IsType B Γ A) (r : HasType B Γ a A) :
    (M.termAt (sectionAt w r)).type = ty M w d :=
  (M.valueType _).trans (M.tyRaw rfl)

def value (d : IsType B Γ A) (r : HasType B Γ a A) : (ty M w d).Value :=
  (M.termAt (sectionAt w r)).asValue (atType M w d r)

theorem actual (d : IsType B Γ A) (r : HasType B Γ a A) :
    (ty M w d).elem (value M w d r) = M.termAt (sectionAt w r) :=
  Tagged.Elem.recover _ _

variable (d : IsType B Γ A) (s : HasType B Γ a A) (t : HasType B Γ b A)

abbrev between := (ty M w d).identity (value M w d s) (value M w d t)

theorem pathType (p : Ordinary.Path B Γ A a b) :
    (M.termAt (sectionAt w p.typed)).type = between M w d s t := by
  apply (M.valueType _).trans
  refine (M.typeName _).agree (.path (M.typeName (family w d)) ?_ ?_) w.wf
    (sectionAt w p.typed).code.ok
  · rw [actual]
    exact M.valueRead (sectionAt w s)
  · rw [actual]
    exact M.valueRead (sectionAt w t)

def path (p : Ordinary.Path B Γ A a b) : (between M w d s t).Value :=
  (M.termAt (sectionAt w p.typed)).asValue (pathType M w d s t p)

theorem realizes (p : Ordinary.Path B Γ A a b) :
    (between M w d s t).elem (path M w d s t p) = M.termAt (sectionAt w p.typed) :=
  Tagged.Elem.recover _ _

theorem reindex {Δ : Context (language L)} (r : Classifying.Arrow Δ (fiber w))
    {j} (q : M.coords.Matches r j) (p : Ordinary.Path B Γ A a b) :
    (((ty M w d).pull j).identity ((value M w d s).pull j) ((value M w d t).pull j)).elem ((path M w d s t p).pull j) = M.termAt ((sectionAt w p.typed).pull r) := by
  rw [← M.subTm r q]
  exact congrArg (fun v => Tagged.Elem.pull v j) (realizes M w d s t p)

variable {P : Ty sig n (m+1)} (c : Covariant B Γ A P)
  (r : Edge B Γ A x y f) (l : Edge B Γ A y z g)
  (e : HasType B Γ u (fiberAt P x))

def unitLaw (i : HasType B Γ x A) :
    (between M w e.regular.out (c.act (idEdge i) e) e).Value :=
  path M w _ _ _ (c.unit i e)

def triangleLaw (q : TwoCell B Γ A x y z f g h k) (ax : Relative.Funext B Γ hi line) :
    (between M w (c.act q.diag e).regular.out (c.act q.diag e)
      (c.act q.side (c.act q.base e))).Value :=
  path M w _ _ _ (DependentTriangle.transportTriangle c q e ax)

def compositionLaw (v : Witness B Γ (isSegal A)) (ax : Relative.Funext B Γ hi line) :
    (between M w (c.act (chosenCell v.typed r l).diag e).regular.out
      (c.act (chosenCell v.typed r l).diag e) (c.act l (c.act r e))).Value :=
  path M w _ _ _ (DependentTriangle.transportComposition c v r l e ax)

end
end RSTT.Simplicial.Split.FreeSegal.PathTransfer
