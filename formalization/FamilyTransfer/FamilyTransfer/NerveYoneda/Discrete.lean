import FamilyTransfer.NerveYoneda.Cylinders

/-!
# Discrete opfibrations and unique interval lifts

Use chosen lifts, with arbitrary targets determined by the arrows.
This gives a construction in both directions without choice.
-/
namespace RSTT.Simplicial.Transfer.NerveYoneda
open Double Geometric Geometric.Nerves
universe u v r s w t

variable {C : Cat.{u,v}} {E : Cat.{r,s}} {W : Double.{w}} {m n k l : Nat}

structure Discrete (P : Functor E C) where
  lift : ∀ (x : E.Obj) (g : C.Mor), P.obj x = C.src g → E.Mor
  src : ∀ x g h, E.src (lift x g h) = x
  over : ∀ x g h, P.mor (lift x g h) = g
  unique : ∀ a b : E.Mor, E.src a = E.src b → P.mor a = P.mor b → a = b

namespace Discrete
open Cylinder
variable {P : Functor E C} (L : Discrete P)

theorem tgt (x g h) : P.obj (E.tgt (L.lift x g h)) = C.tgt g :=
  (P.tgt _).symm.trans (congrArg C.tgt (L.over _ _ _))

theorem same {x x' : E.Obj} {g g' : C.Mor} {h h'}
    (e : x = x') (a : g = g') : L.lift x g h = L.lift x' g' h' :=
  L.unique _ _ ((L.src _ _ _).trans (e.trans (L.src _ _ _).symm))
    ((L.over _ _ _).trans (a.trans (L.over _ _ _).symm))

theorem identity {x g h} (e : g = C.id (P.obj x)) : L.lift x g h = E.id x :=
  L.unique _ _ ((L.src _ _ _).trans (E.src_id _).symm)
    ((L.over _ _ _).trans (e.trans (P.id _).symm))

variable (f : Hom (prod W intervalObject) C.object) (a : Hom W E.object)
  (h : P.onNerve.comp a = f.comp (pinAt W 0)) (z : W.level m n) (d : Arrow m 1)

def rise (i : Fin (m+1)) : E.Mor :=
  L.lift ((a.app z).obj i) (upright f z d i)
    ((congrArg (fun t : C.String m => t.obj i) (Hom.at h z)).trans (vertical f z d i).src.symm)

theorem rise_src (i : Fin (m+1)) : E.src (L.rise f a h z d i) = (a.app z).obj i :=
  L.src _ _ _

theorem rise_over (i : Fin (m+1)) : P.mor (L.rise f a h z d i) = upright f z d i :=
  L.over _ _ _

def obj (i : Fin (m+1)) := E.tgt (L.rise f a h z d i)

theorem obj_over (i : Fin (m+1)) : P.obj (L.obj f a h z d i) = (f.app (z,d)).obj i :=
  (L.tgt _ _ _).trans (vertical f z d i).tgt

def move (i j : Fin (m+1)) (p : i ≤ j) : E.Mor :=
  L.lift (L.obj f a h z d i) ((f.app (z,d)).mor i j p)
    ((L.obj_over f a h z d i).trans ((f.app (z,d)).src i j p).symm)

theorem move_src (i j p) : E.src (L.move f a h z d i j p) = L.obj f a h z d i :=
  L.src _ _ _

theorem move_over (i j p) : P.mor (L.move f a h z d i j p) = (f.app (z,d)).mor i j p :=
  L.over _ _ _

theorem move_tgt (i j p) : E.tgt (L.move f a h z d i j p) = L.obj f a h z d j := by
  let b := L.move f a h z d i j p
  let g := (a.app z).mor i j p
  have lhs : E.tgt (L.rise f a h z d i) = E.src b := (L.move_src _ _ _ _ _ _ _ _).symm
  have rhs : E.tgt g = E.src (L.rise f a h z d j) :=
    ((a.app z).tgt i j p).trans (L.rise_src _ _ _ _ _ _).symm
  have comm : E.seq (L.rise f a h z d i) b = E.seq g (L.rise f a h z d j) := by
    apply L.unique
    · rw [E.first _ _ lhs, E.first _ _ rhs, L.rise_src]
      exact ((a.app z).src i j p).symm
    · have hg : P.mor g = (f.app (z,constAt 0)).mor i j p :=
        congrArg (fun t : C.String m => t.mor i j p) (Hom.at h z)
      rw [P.seq _ _ lhs, P.seq _ _ rhs, L.rise_over, L.rise_over, hg,
        show P.mor b = _ from L.move_over f a h z d i j p]
      exact congrArg Between.mor (square f z d p)
  exact (E.last _ _ lhs).symm.trans ((congrArg E.tgt comm).trans (E.last _ _ rhs))

def string : E.String m where
  obj := L.obj f a h z d
  mor := L.move f a h z d
  src := L.move_src f a h z d
  tgt := L.move_tgt f a h z d
  id i := L.identity (by rw [(f.app (z,d)).id, L.obj_over])
  seq i j k p q := by
    have e := (L.move_tgt f a h z d i j p).trans (L.move_src f a h z d j k q).symm
    apply L.unique
    · rw [E.first _ _ e, L.move_src, L.move_src]
    · rw [P.seq _ _ e, L.move_over, L.move_over, L.move_over, (f.app (z,d)).seq]

def cylinder : Hom (prod W intervalObject) E.object where
  app t := L.string f a h t.1 t.2
  nat := by
    intro k l m n b c t
    obtain ⟨z,d⟩ := t
    have o (i : Fin (k+1)) :
        L.obj f a h (W.pull b c z) (d.comp b) i = L.obj f a h z d (b i) :=
      congrArg E.tgt (L.same
        (congrArg (fun y : E.String k => y.obj i) (a.nat b c z)) (upright_pull f z d b c i))
    apply Cat.String.ext o
    intro i j p
    exact L.same (o i) (congrArg (fun y : C.String k => y.mor i j p) (f.nat b c (z,d)))

theorem cylinder_over : P.onNerve.comp (L.cylinder f a h) = f :=
  Hom.ext fun t => Cat.String.ext (L.obj_over f a h t.1 t.2) (L.move_over f a h t.1 t.2)

theorem cylinder_start : (L.cylinder f a h).comp (pinAt W 0) = a := by
  apply Hom.ext
  intro m n z
  have o (i : Fin (m+1)) : L.obj f a h z (constAt 0) i = (a.app z).obj i := by
    have eq : upright f z (constAt 0) i = C.id (P.obj ((a.app z).obj i)) :=
      (upright_zero f z i).trans (congrArg (fun y : C.String m => C.id (y.obj i)) (Hom.at h z).symm)
    exact (congrArg E.tgt (L.identity eq)).trans (E.tgt_id _)
  apply Cat.String.ext o
  intro i j p
  exact L.unique _ _ ((L.move_src f a h z (constAt 0) i j p).trans
    ((o i).trans ((a.app z).src i j p).symm))
    ((L.move_over f a h z (constAt 0) i j p).trans
      (congrArg (fun y : C.String m => y.mor i j p) (Hom.at h z).symm))

theorem cylinder_unique (g : Hom (prod W intervalObject) E.object)
    (hg : P.onNerve.comp g = f) (ha : g.comp (pinAt W 0) = a) : g = L.cylinder f a h := by
  apply Hom.ext
  intro m n t
  obtain ⟨z,d⟩ := t
  have o (i : Fin (m+1)) : (g.app (z,d)).obj i = L.obj f a h z d i := by
    have e : (vertical g z d i).mor = L.rise f a h z d i := by
      apply L.unique
      · exact (vertical g z d i).src.trans ((congrArg (fun y : E.String m => y.obj i)
          (Hom.at ha z)).trans (L.rise_src f a h z d i).symm)
      · exact (congrArg (fun G => upright G z d i) hg).trans (L.rise_over f a h z d i).symm
    exact (vertical g z d i).tgt.symm.trans (congrArg E.tgt e)
  apply Cat.String.ext o
  intro i j p
  exact L.unique _ _ (((g.app (z,d)).src i j p).trans ((o i).trans (L.move_src f a h z d i j p).symm))
    ((congrArg (fun y : C.String m => y.mor i j p) (Hom.at hg (z,d))).trans
      (L.move_over f a h z d i j p).symm)

def starts : StartLift.{max r s, max u v, w} P.onNerve where
  lift _ := L.cylinder
  over _ := L.cylinder_over
  start _ := L.cylinder_start
  unique _ := L.cylinder_unique

end Discrete
end RSTT.Simplicial.Transfer.NerveYoneda
