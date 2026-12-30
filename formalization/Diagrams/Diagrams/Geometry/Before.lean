import Diagrams.Geometry.Separation
import Foundation.Semantics.Descent.Witness

/-!
# Descent over arbitrary choices of restricted telescope

This argument does not use Basic or its cartesian squares. A different
formation tree can be chosen at every step of the restricted telescope.
-/
namespace RSTT.Simplicial.Split.Geometry
open Ordinary Transfer Transfer.Double Families Descent Descent.Coordinates Classifying
universe u
variable {R : Rule.{u}} {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
  {X : Double.{u}} {p q : Tope sig n}

theorem distinguish (r : Hom X (base B)) (h : Holds B (.disj p q))
    (x y : Element R X)
    (l : x.pull (inc r p) = y.pull (inc r p))
    (k : x.pull (inc r q) = y.pull (inc r q)) : x = y := by
  obtain ⟨d,f⟩ := x
  obtain ⟨d',g⟩ := y
  obtain rfl := (Element.mk.inj l).1
  exact congrArg (Element.mk d) (separated h r f g
    (eq_of_heq (Element.mk.inj l).2) (eq_of_heq (Element.mk.inj k).2))

variable {D : Coordinates theory.bare (Split.split R)}

def SameDisplay (D : Coordinates theory.bare (Split.split R)) : Prop :=
  ∀ {X} {x y : Classifying.Value X}, x.tp = y.tp → Element.d (D.val x) = Element.d (D.val y)

theorem localOfWitness (W : D.Witness) (e : D.base = ground R)
    (d : SameDisplay D) (c : D.Computes) : D.Local := by
  cases D with
  | mk G obj erase proj ty val =>
  change G = _ at e
  subst G
  let D : Coordinates theory.bare (Split.split R) := ⟨ground R,obj,erase,proj,ty,val⟩
  refine ⟨c,?_,?_⟩
  · intro n m B Γ a h A x y w
    have z (x y : Element R (obj (fiber w))) (s : x.d = y.d) : x = y := by
      obtain ⟨d,f⟩ := x
      obtain ⟨d',g⟩ := y
      change d = d' at s
      subst d'
      exact congrArg (Element.mk d) (Hom.ext fun z => False.elim (trueAt ((erase (fiber w)).app z).2 h))
    exact z _ _ (d rfl)
  · intro n m B Γ a p q h l k A x y w
    have onPart {t} (o : Form B.cube t) (i : D.AtTerm (B.add t) Γ a) :
        Element.pull (D.val (sectionAt w x)) (inc (erase (fiber w)) t) =
        Element.pull (D.val (sectionAt w y)) (inc (erase (fiber w)) t) := by
      let r := (Coordinates.inclusion w o).ok.base
      obtain ⟨v,g,s,j⟩ := W.restrict r w
      obtain ⟨z,hz⟩ := factors (R := R) (B := B) (Γ := Γ) (erase (fiber w)) g (erase (fiber v)) o w s
      have pull (x : HasType B Γ a A) : ∃ y : HasType (B.add t) Γ a A,
          Element.pull (D.val (sectionAt w x)) g = D.val (sectionAt v y) := by
        obtain ⟨⟨b,C,y⟩,u,f,k⟩ := W.terms _ (Witness.tuple s.comm j) (sectionAt w x)
        change Tm sig n m at b
        change Ty sig n m at C
        have ub : b = a := u.trans ((Tm.sub_id _).trans (Tm.ps_id _))
        have fc : C = A := f.trans ((Ty.sub_id _).trans (Ty.ps_id _))
        subst b C
        exact ⟨y,k⟩
      obtain ⟨x',hx⟩ := pull x
      obtain ⟨y',hy⟩ := pull y
      erw [← hz]
      exact congrArg (fun v => Element.pull v z) (hx.trans ((i x' y' v).trans hy.symm))
    exact distinguish (erase (fiber w)) h _ _ (onPart (leftForm h) l) (onPart (rightForm h) k)

/-- The generic tree comparison and its mixed reindexing corollary
specialized to the split geometry. -/
theorem basicOfWitness (W : D.Witness) (e : D.base = ground R)
    (d : SameDisplay D) (c : D.Computes) (H : D.Heads) (F : D.Formations) : D.Basic :=
  W.basic ((localOfWitness W e d c).independent H F)

end RSTT.Simplicial.Split.Geometry
