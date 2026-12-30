import FamilyTransfer.NerveYoneda.Representable
import FamilyTransfer.Geometry.Paths

/-!
# The universal arrow from x to the projection of its coslice

On a simplex in the category of elements of C(x,−), the mixed edges are
exactly the displayed vertices. This is a cylinder over the whole coslice.
-/
namespace RSTT.Simplicial.Transfer.NerveYoneda
open Double Geometric Geometric.Nerves
universe u v r s w t

variable {C : Cat.{u,v}} {m n k : Nat}

def constant (W : Double.{w}) (x : C.Obj) : Hom W C.object where
  app _ := (node C x).pull (constAt 0)
  nat _ _ _ := rfl

namespace Cone
variable {x : C.Obj} (z : (represent x).String m) (d : Arrow m 1)
  {i j l : Fin (m+1)}

def arm (i : Fin (m+1)) : Between C x (z.1.obj i) :=
  Between.seq z.2 (edge z.1 (Fin.zero_le i))

theorem arm_zero : arm z 0 = z.2 :=
  (congrArg (Between.seq z.2) (edge_id z.1 0)).trans (Between.right _)

theorem arm_step (p : i ≤ j) : (arm z i).seq (edge z.1 p) = arm z j :=
  (Between.assoc z.2 (edge z.1 (Fin.zero_le i)) (edge z.1 p)).trans
    (congrArg (Between.seq z.2) (edge_seq z.1 (Fin.zero_le i) p))

def obj (i : Fin (m+1)) : C.Obj := if d i = 0 then x else z.1.obj i

def mor (i j : Fin (m+1)) (p : i ≤ j) : C.Mor :=
  if d i = 0 then if d j = 0 then C.id x else (arm z j).mor else z.1.mor i j p

theorem source (i j : Fin (m+1)) (p : i ≤ j) : C.src (mor z d i j p) = obj z d i := by
  unfold mor obj
  split
  · split
    · exact C.src_id _
    · exact (arm z j).src
  · exact z.1.src _ _ _

private theorem from_zero {a b : Fin 2} (h : a ≤ b) (e : b = 0) : a = 0 :=
  Fin.le_antisymm (e ▸ h) (Fin.zero_le _)

theorem target (i j : Fin (m+1)) (p : i ≤ j) : C.tgt (mor z d i j p) = obj z d j := by
  have a := d.mono p
  unfold mor obj
  split
  · split
    · exact C.tgt_id _
    · exact (arm z j).tgt
  · split
    · exact absurd (from_zero a (by assumption)) (by assumption)
    · exact z.1.tgt _ _ _

theorem compose (p : i ≤ j) (q : j ≤ l) :
    C.seq (mor z d i j p) (mor z d j l q) = mor z d i l (Fin.le_trans p q) := by
  have a := d.mono p
  have b := d.mono q
  by_cases h : d j = 0
  · have e : d i = 0 := from_zero a h
    by_cases t : d l = 0
    · simpa only [mor, e, h, t, ite_true, C.src_id] using C.left (C.id x)
    · simpa only [mor, e, h, ite_true, ite_eq_right t, (arm z l).src] using C.left (arm z l).mor
  · have k : d l ≠ 0 := fun t => h (from_zero b t)
    by_cases e : d i = 0
    · simp only [mor, e, ite_true, ite_eq_right h, ite_eq_right k]
      exact congrArg Between.mor (arm_step z q)
    · simpa only [mor, ite_eq_right e, ite_eq_right h] using z.1.seq i j l p q

def simplex : C.String m where
  obj := obj z d
  mor := mor z d
  src := source z d
  tgt := target z d
  id i := by unfold obj mor; split <;> first | rfl | exact z.1.id i
  seq _ _ _ := compose z d

theorem natural (a : Arrow k m) :
    simplex (Family.pull a z) (d.comp a) = (simplex z d).pull a := by
  have e (i : Fin (k+1)) : arm (Family.pull a z) i = arm z (a i) :=
    arm_step z (a.mono (Fin.zero_le i))
  refine Cat.String.ext (fun _ => rfl) ?_
  intro i j p
  change mor (Family.pull a z) (d.comp a) i j p = mor z d (a i) (a j) (a.mono p)
  unfold mor
  rw [e]
  rfl

end Cone

def cone (x : C.Obj) : Directed (constant (represent x).total x) (represent x).π where
  run := ⟨fun z => Cone.simplex z.1 z.2, fun a _ z => Cone.natural z.1 z.2 a⟩
  src := Hom.ext fun _ => Cat.String.ext (fun _ => rfl) (fun _ _ _ => rfl)
  tgt := Hom.ext fun _ => Cat.String.ext (fun _ => rfl) (fun _ _ _ => rfl)

theorem cone_vertical (x : C.Obj) (z : (represent x).total.level m n) (i : Fin (m+1)) :
    (Cylinder.vertical (cone x).run z (constAt 1) i).mor =
      C.seq (Between.mor z.2) (z.1.mor 0 i (Fin.zero_le _)) :=
  congrArg Between.mor (Cone.arm_step z ((Arrow.two (Fin.le_refl i)).mono (Fin.zero_le 1)))

theorem cone_first (x : C.Obj) (z : (represent x).total.level m n) :
    (Cylinder.vertical (cone x).run z (constAt 1) 0).mor = Between.mor z.2 :=
  (cone_vertical x z 0).trans (congrArg Between.mor (Cone.arm_zero z))

end RSTT.Simplicial.Transfer.NerveYoneda
