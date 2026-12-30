import FamilyTransfer.Geometry.Strings

/-!
# Recognizing nerve maps as ordinary functors

The ordinary structures produced by the composition comparison recover
the original map of bisimplicial sets in every bidegree, and conversely.
Composition is only constrained for matching endpoints.
-/
namespace RSTT.Simplicial.Transfer.Geometric.Nerves
open Double
universe u v w r

structure Functor (C : Cat.{u,v}) (D : Cat.{w,r}) where
  obj : C.Obj → D.Obj
  mor : C.Mor → D.Mor
  src : ∀ f, D.src (mor f) = obj (C.src f)
  tgt : ∀ f, D.tgt (mor f) = obj (C.tgt f)
  id : ∀ x, mor (C.id x) = D.id (obj x)
  seq : ∀ f g, C.tgt f = C.src g → mor (C.seq f g) = D.seq (mor f) (mor g)

variable {C : Cat.{u,v}} {D : Cat.{w,r}}

/-- Read composition directly from the long edge of a single triangle.
This keeps recognition independent of strict lifting for higher horns. -/
theorem map_seq (F : Hom C.object D.object) (f g : C.Mor) (p : C.tgt f = C.src g) :
    mapMor F (C.seq f g) = D.seq (mapMor F f) (mapMor F g) := by
  let t := triangle C f g p
  have e (i j : Fin 3) (q : i ≤ j) := readMor F (n := 0) t i j q
  exact (e 0 2 (by decide)).trans
    (((F.app (n := 0) t).seq 0 1 2 (by decide) (by decide)).symm.trans
      (congr (congrArg D.seq (e 0 1 (by decide)).symm) (e 1 2 (by decide)).symm))

def toFunctor (F : Hom C.object D.object) : Functor C D :=
  ⟨mapObj F, mapMor F, map_src F, map_tgt F, map_id F, map_seq F⟩

def Functor.act (F : Functor C D) {m : Nat} (a : C.String m) : D.String m where
  obj i := F.obj (a.obj i)
  mor i j p := F.mor (a.mor i j p)
  src i j p := (F.src _).trans (congrArg F.obj (a.src i j p))
  tgt i j p := (F.tgt _).trans (congrArg F.obj (a.tgt i j p))
  id i := (congrArg F.mor (a.id i)).trans (F.id _)
  seq i j k p q :=
    (F.seq _ _ ((a.tgt i j p).trans (a.src j k q).symm)).symm.trans
      (congrArg F.mor (a.seq i j k p q))

def Functor.onNerve (F : Functor C D) : Hom C.object D.object where
  app a := F.act a
  nat _ _ _ := rfl

theorem recover (F : Hom C.object D.object) : (toFunctor F).onNerve = F := by
  apply Hom.ext
  intro m n a
  exact Cat.String.ext (readObj F a) (readMor F a)

theorem recognize (F : Functor C D) : toFunctor F.onNerve = F := rfl

end RSTT.Simplicial.Transfer.Geometric.Nerves
