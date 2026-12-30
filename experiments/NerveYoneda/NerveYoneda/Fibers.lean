import NerveYoneda.Naturality

/-!
# Recovering a discrete opfibration from its fibers

Over the nerve of the base, the nerve of the total category is isomorphic
to the element display of the covariant functor of fibers.
-/
namespace RSTT.Simplicial.Transfer.NerveYoneda
open Double Geometric Geometric.Nerves
universe u v r s w t

namespace Discrete
variable {C : Cat.{u,v}} {E : Cat.{r,s}} {P : Functor E C} (L : Discrete P)
  {m n : Nat} {x y z : C.Obj}

abbrev Fiber (P : Functor E C) (x : C.Obj) := {a : E.Obj // P.obj a = x}

def push (f : Between C x y) (a : Fiber P x) : Fiber P y :=
  ⟨E.tgt (L.lift a.val f.mor (a.property.trans f.src.symm)), (L.tgt _ _ _).trans f.tgt⟩

theorem push_id (a : Fiber P x) : L.push (.id x) a = a := by
  apply Subtype.ext
  have e : (Between.id x).mor = C.id (P.obj a.val) := congrArg C.id a.property.symm
  exact (congrArg E.tgt (L.identity e)).trans (E.tgt_id a.val)

theorem push_seq (f : Between C x y) (g : Between C y z) (a : Fiber P x) :
    L.push (f.seq g) a = L.push g (L.push f a) := by
  let i := L.lift a.val f.mor (a.property.trans f.src.symm)
  let j := L.lift (L.push f a).val g.mor ((L.push f a).property.trans g.src.symm)
  let k := L.lift a.val (f.seq g).mor (a.property.trans (f.seq g).src.symm)
  have h : E.tgt i = E.src j := (L.src _ _ _).symm
  have e : k = E.seq i j := by
    apply L.unique
    · exact (L.src _ _ _).trans (((E.first i j h).trans (L.src _ _ _)).symm)
    · exact (L.over _ _ _).trans
        ((congr (congrArg C.seq (L.over _ _ _)) (L.over _ _ _)).symm.trans (P.seq i j h).symm)
  exact Subtype.ext ((congrArg E.tgt e).trans (E.last i j h))

def fibers : Family.{u,v,r} C where
  obj := Fiber P
  map := L.push
  id _ := L.push_id
  seq := L.push_seq

theorem starts_action (f : Between C x y) (a : Fiber P x) :
    (L.fibers.map f a).val = E.tgt (readLine (L.starts.lift unitParam.{w}
      (line f.mor) (point a.val) (StartLift.compatible _ _ (a.property.trans f.src.symm)))) := by
  change _ = E.tgt (L.starts.discrete.lift a.val f.mor (a.property.trans f.src.symm))
  rw [discrete_starts]
  rfl

def classify (s : E.String m) : L.fibers.String m := ⟨P.act s, ⟨s.obj 0,rfl⟩⟩

theorem classified (s : E.String m) (i : Fin (m+1)) :
    L.fibers.map (edge (P.act s) (Fin.zero_le i)) ⟨s.obj 0,rfl⟩ = ⟨s.obj i,rfl⟩ := by
  have e : L.lift (s.obj 0) (P.mor (s.mor 0 i (Fin.zero_le i)))
      ((congrArg P.obj (s.src 0 i _)).symm.trans (P.src _).symm) =
      s.mor 0 i (Fin.zero_le i) :=
    L.unique _ _ ((L.src _ _ _).trans (s.src _ _ _).symm) (L.over _ _ _)
  exact Subtype.ext ((congrArg E.tgt e).trans (s.tgt _ _ _))

def compare : Hom E.object L.fibers.total where
  app s := L.classify s
  nat a _ s := congrArg (fun x => Sigma.mk ((P.act s).pull a) x) (L.classified s (a 0)).symm

theorem classify_inj {s t : E.String m} (e : L.classify s = L.classify t) : s = t := by
  have a : P.act s = P.act t := (Sigma.mk.inj e).1
  have o : s.obj 0 = t.obj 0 := congrArg (fun z : L.fibers.String m => z.2.val) e
  have mor (i j p) (h : s.obj i = t.obj i) : s.mor i j p = t.mor i j p :=
    L.unique _ _ ((s.src i j p).trans (h.trans (t.src i j p).symm))
      (congrArg (fun b : C.String m => b.mor i j p) a)
  have obj (i : Fin (m+1)) : s.obj i = t.obj i :=
    (s.tgt 0 i (Fin.zero_le i)).symm.trans
      ((congrArg E.tgt (mor 0 i _ o)).trans (t.tgt _ _ _))
  exact Cat.String.ext obj fun i j p => mor i j p (obj i)

section

variable (b : C.String m) (a : Fiber P (b.obj 0))

def atIndex (i : Fin (m+1)) : Fiber P (b.obj i) :=
  L.push (edge b (Fin.zero_le i)) a

def along (i j : Fin (m+1)) (p : i ≤ j) :=
  L.lift (L.atIndex b a i).val (b.mor i j p) ((L.atIndex b a i).property.trans (b.src i j p).symm)

theorem along_tgt (i j p) : E.tgt (L.along b a i j p) = (L.atIndex b a j).val := by
  have e : L.push (edge b p) (L.atIndex b a i) = L.atIndex b a j :=
    (L.push_seq (edge b (Fin.zero_le i)) (edge b p) a).symm.trans
      (congrArg (fun f => L.push f a) (edge_seq b (Fin.zero_le i) p))
  exact congrArg Subtype.val e

def chain : E.String m where
  obj i := (L.atIndex b a i).val
  mor := L.along b a
  src _ _ _ := L.src _ _ _
  tgt := L.along_tgt b a
  id i := L.identity ((b.id i).trans (congrArg C.id (L.atIndex b a i).property.symm))
  seq i j k p q := by
    have h : E.tgt (L.along b a i j p) = E.src (L.along b a j k q) :=
      (L.along_tgt _ _ _ _ _).trans (L.src _ _ _).symm
    apply L.unique
    · exact ((E.first _ _ h).trans (L.src _ _ _)).trans (L.src _ _ _).symm
    · exact (P.seq _ _ h).trans ((congr (congrArg C.seq (L.over _ _ _)) (L.over _ _ _)).trans
        ((b.seq i j k p q).trans (L.over _ _ _).symm))

theorem chain_over : P.act (L.chain b a) = b :=
  Cat.String.ext (fun i => (L.atIndex b a i).property) (fun _ _ _ => L.over _ _ _)

private theorem string_ext {s t : L.fibers.String m} (e : s.1 = t.1) (h : s.2.val = t.2.val) :
    s = t := by
  obtain ⟨s,x⟩ := s
  obtain ⟨t,y⟩ := t
  change s = t at e
  subst t
  exact congrArg (fun a => Sigma.mk s a) (Subtype.ext h)

theorem classify_chain : L.classify (L.chain b a) = ⟨b,a⟩ := by
  apply L.string_ext (L.chain_over b a)
  have e : L.atIndex b a 0 = a :=
    (congrArg (fun f => L.push f a) (edge_id b 0)).trans (L.push_id a)
  exact congrArg Subtype.val e

end

def rebuild : Hom L.fibers.total E.object where
  app z := L.chain z.1 z.2
  nat b c z := by
    apply L.classify_inj
    exact (L.classify_chain _ _).trans
      ((congrArg (L.fibers.total.pull b c) (L.classify_chain z.1 z.2).symm).trans
        (L.compare.nat b c _).symm)

def comparison : Double.Equiv E.object L.fibers.total where
  hom := L.compare
  inv := L.rebuild
  left _ := L.classify_inj (L.classify_chain _ _)
  right z := L.classify_chain z.1 z.2

theorem over_comparison : L.fibers.π.comp L.comparison.hom = P.onNerve := rfl

theorem over_inverse : P.onNerve.comp L.comparison.inv = L.fibers.π :=
  Hom.ext fun z => L.chain_over z.1 z.2

end Discrete
end RSTT.Simplicial.Transfer.NerveYoneda
