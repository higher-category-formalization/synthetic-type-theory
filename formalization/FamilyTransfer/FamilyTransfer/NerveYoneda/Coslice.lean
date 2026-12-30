import FamilyTransfer.NerveYoneda.Initial
import FamilyTransfer.NerveYoneda.Naturality

/-!
# Dependent Yoneda for strict displays

The universal arrow restricts to the identity at the origin. Lifting
it from that identity contracts the whole category of elements.
The dependent statement takes arbitrary strict displays over this total
object, with no assumption that they come from ordinary functors.
-/
namespace RSTT.Simplicial.Transfer.NerveYoneda
open Double Geometric Geometric.Nerves
universe u v r s w t

open Families Family

variable {C : Cat.{u,v}} {F : Family.{u,v,w} C} {x : C.Obj} {m n : Nat}

theorem cone_action (a : F.obj x) (z : (represent x).total.level m n) :
    value ((coneBase x).extend F.starts (atElement (F := F) Families.one a)) z =
      F.map z.2 a := by
  let s := atElement (F := F) Families.one a
  let b : Sec F.π ((cone x).run.comp (pinAt _ 0)) :=
    ⟨s.map.comp (Families.unique _), (coneBase x).seed s⟩
  have e : value b z = a := eq_of_heq (Sigma.mk.inj (unpack b z).symm).2
  have g : (Cylinder.vertical (cone x).run z (constAt 1) 0 : Between C x (z.1.obj 0)) = z.2 :=
    Between.ext (cone_first x z)
  have k : value ((coneBase x).extend F.starts s) z =
      F.map (Cylinder.vertical (cone x).run z (constAt 1) 0) (value b z) :=
    eq_of_heq (Sigma.mk.inj (unpack ((coneBase x).extend F.starts s) z).symm).2
  exact k.trans ((congrArg (fun t => F.map t (value b z)) g).trans (congrArg (F.map z.2) e))

theorem cone_endpoint (x : C.Obj) :
    ((coneBase x).extend (represent x).starts
      (atElement (F := represent x) Families.one (Between.id x))).map =
        Hom.id (represent x).total := by
  apply Hom.ext
  intro m n z
  let s := (coneBase x).extend (represent x).starts
    (atElement (F := represent x) Families.one (Between.id x))
  have e : value s z = z.2 :=
    (cone_action (F := represent x) (Between.id x) z).trans (Between.left z.2)
  exact (unpack s z).trans (congrArg (fun y => Sigma.mk z.1 y) e)

def contract (x : C.Obj) : Contraction (Hom.id (represent x).total) (origin x) where
  run := (represent x).starts.lift _ (cone x).run _
    ((coneBase x).seed (atElement (F := represent x) Families.one (Between.id x)))
  src := (represent x).starts.start _ _ _ _
  tgt := cone_endpoint x
  fixed := (coneBase x).lift_fixed (represent x).starts (represent x).starts
    (atElement (F := represent x) Families.one (Between.id x))

theorem contract_over (x : C.Obj) : (represent x).π.comp (contract x).run = (coneBase x).run :=
  (represent x).starts.over _ _ _ ((coneBase x).seed
    (atElement (F := represent x) Families.one (Between.id x)))

namespace Yoneda

variable {E : Double.{w}} {p : Hom E (represent x).total}
  (S : StartLift.{w,max u v,max u v} p) (S₀ : StartLift.{w,max u v,0} p)

abbrev Dependent (p : Hom E (represent x).total) := Sec p (Hom.id (represent x).total)

def induction (u : Sec p (origin x)) : Dependent p := (contract x).extend S u

include S₀ in
theorem induction_beta (u : Sec p (origin x)) :
    (induction S u).pull (origin x) = u :=
  (contract x).evaluate_extend S S₀ u

theorem induction_eta (s : Dependent p) :
    induction S (s.pull (origin x)) = s :=
  (contract x).section_eta S s

end Yoneda
end RSTT.Simplicial.Transfer.NerveYoneda
