import OpenReedy.Agreement
import Foundation.Semantics.Descent.Soundness

/-!
# The classifying realization

All equations of the untagged split model follow from readings at the
chosen generic environments. Separation applies even to sections not
given by syntax, using the two cartesian comparison maps.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

open Classifying Descent Descent.Coordinates
namespace Model
variable {L : Profile} (M : Model.{u} L) {Γ Δ : Context (language L)}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {n m : Nat} {D : Base (language L) n} {G : Ctx sig n m}

theorem faces {p : Tope sig n} (w : WFContext D G) (h : Form D.cube p)
    (x y : Element admissible (M.space (fiber w)))
    (k : x.pull (M.basic.eval (Coordinates.inclusion w h)) =
      y.pull (M.basic.eval (Coordinates.inclusion w h))) :
    x.pull (inc (M.env (fiber w)).pts p) = y.pull (inc (M.env (fiber w)).pts p) := by
  let r := (M.env (fiber w)).pts
  have c := M.basic.faces_cartesian w (w.weaker h) (Coordinates.inclusion w h).ok.base
  obtain ⟨u,_,j,_⟩ := c.factor (strengthen r p) (inc r p) rfl
  change x.pull (inc r p) = y.pull (inc r p)
  erw [← j]
  exact congrArg (fun v => Element.pull v u) k

theorem covers : M.coords.Covers where
  toCoherent := M.coherent
  empty := by
    intro n m D G h w x y t
    exact empty_terms (R := admissible) (M.env (fiber w)).pts h x y t
  separated := by
    intro n m D G p q h w x y t l k
    exact detect (R := admissible) (M.env (fiber w)).pts h x y t
      (M.faces w (leftForm h) x y l) (M.faces w (rightForm h) x y k)
  branches h _ _ _ _ _ :=
    ⟨M.computes (.left (bySlot (h.context.cons (leftForm h)) .here)),
     M.computes (.right (bySlot (h.context.cons (rightForm h)) .here))⟩

theorem equations : M.coords.Equations where
  toCovers := M.covers
  signature := ⟨M.valid⟩
  path h x y _ _ _ := M.typeEq (.pathEq h x y)
  pi h k _ _ := M.typeEq (.piEq h.regular.out.1 h k)
  sigma h k _ _ := M.typeEq (.sigmaEq h.regular.out.1 h k)
  ext i w h k _ _ := M.typeEq (.extEq i w h k)
  lam d h _ := M.termEq (.lamEq d h)
  extLam i w d x h k _ _ := M.termEq (.extLamEq i w d x h k)
  j u e v r t _ _ _ _ _ w := by
    let a := sectionAt w (.idElim u.regular.out.1 v.regular.out.2.1 t.regular.out.2.1)
    let b := sectionAt w (.idElim u.regular.out.2 (.conv v.regular.out.2.2 e)
      (.conv t.regular.out.2.2 r))
    exact congrArg Tagged.Elem.forget (M.terms (a := a) (b := b) u (.jEq u e v r t))
  jBeta f x d := M.termEq (.jBeta f x d)
  piBeta a b x := M.termEq (.piBeta a b x)
  piEta f := M.termEq (.piEta f)
  fstBeta a p x y := M.termEq (.fstBeta a p x y)
  sndBeta a p x y h _ := M.termEq (.sndBeta a p x y h)
  sigmaEta z := M.termEq (.sigmaEta z)
  boundary f h k := M.termEq (.boundary f h k)
  extBeta i w c x y h s u _ := M.termEq (.extBeta i w c x y h s u)
  extEta f := M.termEq (.extEta f)

def realization : Realization (Classifying.model (language L)) Split.model.{u} :=
  M.equations.laws.functor.realization

theorem recover (x : Classifying.Value Γ) :
    (Classifying.interpret (M.equations.laws.functor.classifier
      (X := Γ) (Quotient.mk _ x.code)) x.ok).val = (M.termAt x).forget :=
  M.equations.realization x

end Model
end
end RSTT.Simplicial.Split.Open
