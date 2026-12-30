import Diagrams.Geometry.Ground
import Diagrams.Extension

/-! Move a shape through a whole ordinary telescope. The product
presentation is the one used by the extension display. -/
namespace RSTT.Simplicial.Split.Geometry
open Ordinary Transfer Transfer.Double Families Families.Extension
universe u
variable {n : Nat} {B : Base theory.bare n} {X W E V : Double.{u}} {I : Cube sig}
  {C D : Shape I} {R : Rule.{u}}

def enter (r : Hom X (base B)) (D : Shape I) : Hom (prod X (geo D)) (base (B.over D)) :=
  pair (Split.forget _) ((Families.enter B D).comp
    (over ((snd _ _).comp r) (geo D)))

theorem product (r : Hom X (base B)) (w : WF B.cube B.faces) (D : Shape I) :
    (Split.split R).Cartesian ((ground R).act (BaseMap.enter (B := B) w D))
      r (enter r D) (fst X (geo D)) := by
  refine ⟨?_,?_⟩
  · exact Hom.ext fun z => Prod.ext
      ((show ∀ x y : PUnit.{u+1}, x = y from fun _ _ => Subsingleton.elim _ _) _ _) rfl
  intro Y u v e
  let k := (snd _ _).comp ((Families.split B D w).comp ((snd _ _).comp u))
  refine ⟨pair v k,?_,rfl,?_⟩
  · apply Hom.ext; intro m l z
    refine Prod.ext ((show ∀ x y : PUnit.{u+1}, x = y from fun _ _ => Subsingleton.elim _ _) _ _) ?_
    apply Subtype.ext; funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg (fun a => a.2.val j) (Hom.at e.symm z)
  · intro t ht hv
    exact Hom.ext fun z => Prod.ext (Hom.at hv z)
      (Subtype.ext (congrArg (fun a => a.2.val 0) (Hom.at ht z)))

theorem move (T : (Split.split R).Tel (base B) X) (w : WF B.cube B.faces) (D : Shape I) :
    let g := (ground R).act (BaseMap.enter (B := B) w D)
    let Y := (T.rebase g).total
    ∃ (f : Hom (prod X (geo D)) Y) (k : Hom Y (prod X (geo D))),
      k.comp f = .id _ ∧ f.comp k = .id _ ∧ Hom.comp (T.rebase g).map f = fst X _ ∧
      Hom.comp (T.rebase g).suffix.proj f = enter T.proj D := by
  intro g Y
  have a := T.cartesian g
  have c := product (R := R) (B := B) T.proj w D
  obtain ⟨f,u,v,h⟩ := a.factor _ _ c.comm.symm
  obtain ⟨k,l,j,s⟩ := c.factor _ _ a.comm.symm
  refine ⟨f,k,?_,?_,v,u⟩
  · have z := c.factor (enter T.proj D) (fst X _) c.comm.symm
    obtain ⟨_,_,_,uniq⟩ := z
    exact (uniq _ (by erw [← (Split.split R).assoc,l]; exact u)
      (by erw [← (Split.split R).assoc,j]; exact v)).trans (uniq _ rfl rfl).symm
  · obtain ⟨_,_,_,uniq⟩ := a.factor _ _ a.comm.symm
    exact (uniq _ (by erw [← (Split.split R).assoc,u]; exact l)
      (by erw [← (Split.split R).assoc,v]; exact j)).trans (uniq _ rfl rfl).symm

def point (r : Hom X (base B)) {s : Point sig n}
    (hs : Typed B.cube s I) (d : Holds B (D.atPoint s)) :=
  (coordinates hs d).comp ((snd _ _).comp r)

theorem member (r : Hom X (base B)) {s : Point sig n}
    (hs : Typed B.cube s I) (d : Holds B (D.atPoint s)) :
    (enter r D).comp (pair (.id _) (point r hs d)) =
      Hom.comp ((ground R).act (BaseMap.member hs d)) r := by
  apply Hom.ext; intro m k z
  refine Prod.ext ((show ∀ x y : PUnit.{u+1}, x = y from fun _ _ => Subsingleton.elim _ _) _ _) ?_
  apply Subtype.ext; funext i
  cases i using Fin.cases <;> rfl

theorem evaluation (r : Hom X (base B)) (i : Shape.Inclusion theory C D)
    {p : Hom E V} {a : Hom (prod X (geo D)) V}
    {b : Sec p (a.comp (Families.base X (embed i)))} (t : Term b)
    {s u : Point sig n} (hs : Typed B.cube s I) (hu : Typed B.cube u I)
    (d : Holds B (D.atPoint s)) (e : Holds B (D.atPoint u)) (h : Holds B (.eq s u)) :
    (eval t (point r hs d)).map = (eval t (point r hu e)).map := by
  unfold point
  rw [pointEq hs hu d e h]

end RSTT.Simplicial.Split.Geometry
