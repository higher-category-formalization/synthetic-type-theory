import Geometric.Paths
import Geometric.Recognize

/-!
# The two triangles of a naturality square (RS 6.6)

Use the actual representable square. Its two monotone surjections
[2] → [1] in the two possible orders give triangles with a common
long edge. The computation applies to any square in a nerve.
-/
namespace RSTT.Simplicial.Transfer.Geometric
open Double

def early : Arrow 2 1 where
  fn i := if i.val = 0 then 0 else 1
  mono := by
    intro i j h
    split <;> split <;> first | decide | omega

def late : Arrow 2 1 where
  fn i := if i.val = 2 then 1 else 0
  mono := by
    intro i j h
    split <;> split <;> first | decide | omega

namespace Nerves
universe u v w r
variable {C : Cat.{u,v}} {D : Cat.{w,r}} {m : Nat}

def represent (a : C.String m) : Hom (simplexAt m) C.object where
  app z := a.pull z
  nat _ _ _ := rfl

abbrev vertex (C : Cat.{u,v}) (x : C.Obj) : Hom intervalObject C.object :=
  (represent (node C x)).comp (horizontal (⟨fun _ => constAt 0, fun _ _ => rfl⟩ :
    Map (standard 1) (standard 0)))

abbrev side (C : Cat.{u,v}) (f : C.Mor) : Hom intervalObject C.object := represent (arrow C f)

def read (p : Hom intervalObject D.object) : D.Mor :=
  (p.app (n := 0) (Arrow.id 1)).mor 0 1 (by decide)

theorem side_src (f : C.Mor) :
    (side C f).app (n := 0) (constAt 0 : Arrow 1 1) =
      (vertex C (C.src f)).app (n := 0) (.id 1) :=
  arrow_ext ((arrow C f).id 0)

theorem side_tgt (f : C.Mor) :
    (side C f).app (n := 0) (constAt 1 : Arrow 1 1) =
      (vertex C (C.tgt f)).app (n := 0) (.id 1) :=
  arrow_ext (((arrow C f).id 1).trans (congrArg C.id (C.src_id _)))

namespace Square
variable (z : Hom (prod intervalObject intervalObject) D.object)

def leg (u v : Arrow 1 1) : D.Mor :=
  (z.app (n := 0) (u,v)).mor 0 1 (by decide)

def triangle (u v : Arrow 2 1) : D.String 2 := z.app (n := 0) (u,v)

theorem side_eq (u v : Arrow 2 1) (a b : Arrow 1 1) {i j : Fin 3} (p : i ≤ j)
    (e : a = u.comp (.two p)) (h : b = v.comp (.two p)) :
    leg z a b = (triangle z u v).mor i j p := by
  subst a b
  exact congrArg (fun x : D.String 1 => x.mor 0 1 (by decide))
    (z.nat (.two p) (.id 0) (u,v))

theorem first :
    D.seq (leg z (.id 1) (constAt 0)) (leg z (constAt 1) (.id 1)) =
      leg z (.id 1) (.id 1) := by
  rw [side_eq z early late (.id 1) (constAt 0) (show (0 : Fin 3) ≤ 1 by decide)
      (Arrow.pair_ext rfl rfl) (Arrow.pair_ext rfl rfl),
    side_eq z early late (constAt 1) (.id 1) (show (1 : Fin 3) ≤ 2 by decide)
      (Arrow.pair_ext rfl rfl) (Arrow.pair_ext rfl rfl),
    side_eq z early late (.id 1) (.id 1) (show (0 : Fin 3) ≤ 2 by decide)
      (Arrow.pair_ext rfl rfl) (Arrow.pair_ext rfl rfl)]
  exact (triangle z early late).seq 0 1 2 _ _

theorem second :
    D.seq (leg z (constAt 0) (.id 1)) (leg z (.id 1) (constAt 1)) =
      leg z (.id 1) (.id 1) := by
  rw [side_eq z late early (constAt 0) (.id 1) (show (0 : Fin 3) ≤ 1 by decide)
      (Arrow.pair_ext rfl rfl) (Arrow.pair_ext rfl rfl),
    side_eq z late early (.id 1) (constAt 1) (show (1 : Fin 3) ≤ 2 by decide)
      (Arrow.pair_ext rfl rfl) (Arrow.pair_ext rfl rfl),
    side_eq z late early (.id 1) (.id 1) (show (0 : Fin 3) ≤ 2 by decide)
      (Arrow.pair_ext rfl rfl) (Arrow.pair_ext rfl rfl)]
  exact (triangle z late early).seq 0 1 2 _ _

end Square

variable {F G : Hom C.object D.object} (α : Directed F G)

def atObject (x : C.Obj) : Hom intervalObject D.object :=
  α.run.comp (Families.pair (vertex C x) (.id intervalObject))

def component (x : C.Obj) : D.Mor := read (atObject α x)

def square (f : C.Mor) : Hom (prod intervalObject intervalObject) D.object :=
  α.run.comp (Families.over (side C f) intervalObject)

def mixed (f : C.Mor) : D.Mor := Square.leg (square α f) (.id 1) (.id 1)

theorem component_src (x : C.Obj) : D.src (component α x) = mapObj F x := by
  let a := (atObject α x).app (n := 0) (Arrow.id 1)
  have e : (atObject α x).app (n := 0) (.vertex 0) = F.app (n := 0) (node C x) :=
    Hom.at α.src _
  exact (a.src 0 1 _).trans (congrArg (fun y : D.String 0 => y.obj 0)
    (((atObject α x).nat (.vertex 0) (.id 0) (.id 1)).symm.trans e))

theorem component_tgt (x : C.Obj) : D.tgt (component α x) = mapObj G x := by
  let a := (atObject α x).app (n := 0) (Arrow.id 1)
  have e : (atObject α x).app (n := 0) (.vertex 1) = G.app (n := 0) (node C x) :=
    Hom.at α.tgt _
  exact (a.tgt 0 1 _).trans (congrArg (fun y : D.String 0 => y.obj 0)
    (((atObject α x).nat (.vertex 1) (.id 0) (.id 1)).symm.trans e))

theorem first (f : C.Mor) :
    D.seq (mapMor F f) (component α (C.tgt f)) = mixed α f := by
  have a : Square.leg (square α f) (.id 1) (constAt 0) = mapMor F f :=
    congrArg (fun y : D.String 1 => y.mor 0 1 (by decide))
      (Hom.at α.src (n := 0) (arrow C f))
  have b : Square.leg (square α f) (constAt 1) (.id 1) = component α (C.tgt f) :=
    congrArg (fun y : C.String 1 =>
      (α.run.app (n := 0) (y,Arrow.id 1)).mor 0 1 (by decide)) (side_tgt f)
  rw [← a,← b]
  exact Square.first _

theorem second (f : C.Mor) :
    D.seq (component α (C.src f)) (mapMor G f) = mixed α f := by
  have a : Square.leg (square α f) (constAt 0) (.id 1) = component α (C.src f) :=
    congrArg (fun y : C.String 1 =>
      (α.run.app (n := 0) (y,Arrow.id 1)).mor 0 1 (by decide)) (side_src f)
  have b : Square.leg (square α f) (.id 1) (constAt 1) = mapMor G f :=
    congrArg (fun y : D.String 1 => y.mor 0 1 (by decide))
      (Hom.at α.tgt (n := 0) (arrow C f))
  rw [← a,← b]
  exact Square.second _

theorem natural (f : C.Mor) :
    D.seq (mapMor F f) (component α (C.tgt f)) =
      D.seq (component α (C.src f)) (mapMor G f) :=
  (first α f).trans (second α f).symm

end Nerves
end RSTT.Simplicial.Transfer.Geometric
