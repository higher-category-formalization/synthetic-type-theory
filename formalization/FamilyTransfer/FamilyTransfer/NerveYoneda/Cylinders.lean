import FamilyTransfer.NerveYoneda.StartLift

/-!
# Reading a cylinder in an ordinary nerve

At every parameter simplex, the arrows from the bottom to a chosen monotone
section of the interval form a commuting ladder. Its squares are the two
triangles in the cylinder. No hypothesis on the parameter object is used.
-/
namespace RSTT.Simplicial.Transfer.NerveYoneda
open Double Geometric Geometric.Nerves
universe u v r s w t

structure Between (C : Cat.{u,v}) (x y : C.Obj) where
  mor : C.Mor
  src : C.src mor = x
  tgt : C.tgt mor = y

variable {C : Cat.{u,v}} {E : Cat.{r,s}} {W : Double.{w}} {m n k l : Nat}

namespace Between
variable {x y z a : C.Obj}

@[ext] theorem ext {f g : Between C x y} (h : f.mor = g.mor) : f = g := by
  cases f; cases g; cases h; rfl

def id (x : C.Obj) : Between C x x := ⟨C.id x, C.src_id x, C.tgt_id x⟩

def seq (f : Between C x y) (g : Between C y z) : Between C x z :=
  ⟨C.seq f.mor g.mor, (C.first _ _ (f.tgt.trans g.src.symm)).trans f.src,
    (C.last _ _ (f.tgt.trans g.src.symm)).trans g.tgt⟩

theorem left (f : Between C x y) : (id x).seq f = f :=
  ext (by change C.seq (C.id x) f.mor = _; simpa only [f.src] using C.left f.mor)

theorem right (f : Between C x y) : f.seq (id y) = f :=
  ext (by change C.seq f.mor (C.id y) = _; simpa only [f.tgt] using C.right f.mor)

theorem assoc (f : Between C x y) (g : Between C y z) (h : Between C z a) :
    (f.seq g).seq h = f.seq (g.seq h) :=
  ext (C.assoc _ _ _ (f.tgt.trans g.src.symm) (g.tgt.trans h.src.symm))

end Between

def edge (b : C.String m) {i j : Fin (m+1)} (h : i ≤ j) : Between C (b.obj i) (b.obj j) :=
  ⟨b.mor i j h, b.src i j h, b.tgt i j h⟩

theorem edge_id (b : C.String m) (i : Fin (m+1)) :
    edge b (Fin.le_refl i) = Between.id _ := Between.ext (b.id i)

theorem edge_seq (b : C.String m) {i j k : Fin (m+1)} (p : i ≤ j) (q : j ≤ k) :
    (edge b p).seq (edge b q) = edge b (Fin.le_trans p q) := Between.ext (b.seq i j k p q)

namespace Cylinder

variable (f : Hom (prod W intervalObject) C.object) (z : W.level m n)
  (d : Arrow m 1) {i j : Fin (m+1)}

def segment (a : Arrow k m) (b : Arrow k 1) : C.String k :=
  f.app (W.pull a (.id n) z, b)

theorem restrict (a : Arrow k m) (b : Arrow k 1) (c : Arrow l k) :
    segment f z (a.comp c) (b.comp c) = (segment f z a b).pull c := by
  have h := f.nat c (.id n) (W.pull a (.id n) z, b)
  change segment f (W.pull a (.id n) z) c (b.comp c) = _ at h
  unfold segment at *
  rw [W.comp] at h
  exact h

theorem read_edge (a : Arrow k m) (b : Arrow k 1) {i j : Fin (k+1)} (e : i ≤ j) :
    (segment f z (.two (a.mono e)) (.two (b.mono e))).mor 0 1 (by decide) =
      (segment f z a b).mor i j e := by
  rw [← a.select e, ← b.select e, restrict]
  rfl

def upright (i : Fin (m+1)) : C.Mor :=
  (segment f z (.two (Fin.le_refl i)) (.two (Fin.zero_le (d i)))).mor 0 1 (by decide)

theorem vertex (a : Arrow k m) (b : Arrow k 1) (i : Fin (k+1)) :
    (segment f z a b).obj i = (segment f z (.vertex (a i)) (.vertex (b i))).obj 0 :=
  congrArg (fun y : C.String 0 => y.obj 0) (restrict f z a b (.vertex i)).symm

theorem at_id (d : Arrow m 1) : segment f z (.id m) d = f.app (z,d) := by
  unfold segment
  rw [W.id]

def vertical (i : Fin (m+1)) :
    Between C ((f.app (z,constAt 0)).obj i) ((f.app (z,d)).obj i) where
  mor := upright f z d i
  src := by
    rw [← at_id]
    exact ((segment f z (.two (Fin.le_refl i)) (.two (Fin.zero_le (d i)))).src 0 1
      (by decide)).trans ((vertex _ _ _ _ 0).trans (vertex f z (.id m) (constAt 0) i).symm)
  tgt := by
    rw [← at_id]
    exact ((segment f z (.two (Fin.le_refl i)) (.two (Fin.zero_le (d i)))).tgt 0 1
      (by decide)).trans ((vertex _ _ _ _ 1).trans (vertex f z (.id m) d i).symm)

theorem square (e : i ≤ j) :
    (vertical f z d i).seq (edge (f.app (z,d)) e) =
      (edge (f.app (z,constAt 0)) e).seq (vertical f z d j) := by
  apply Between.ext
  let a := Arrow.three (Fin.le_refl i) e
  let b := Arrow.three (Fin.zero_le (d i)) (d.mono e)
  let a' := Arrow.three e (Fin.le_refl j)
  let b' := Arrow.three (Fin.le_refl 0) (Fin.zero_le (d j))
  have e01 : (0 : Fin 3) ≤ 1 := by decide
  have e12 : (1 : Fin 3) ≤ 2 := by decide
  have e02 : (0 : Fin 3) ≤ 2 := by decide
  have top := read_edge f z (.id m) d e
  have bot := read_edge f z (.id m) (constAt 0) e
  rw [at_id] at top bot
  have t : (f.app (z,d)).mor i j e = (segment f z a b).mor 1 2 e12 :=
    top.symm.trans (read_edge f z a b e12)
  have u : (f.app (z,constAt 0)).mor i j e = (segment f z a' b').mor 0 1 e01 :=
    bot.symm.trans (read_edge f z a' b' e01)
  exact ((congr (congrArg C.seq (read_edge f z a b e01)) t).trans
      (((segment f z a b).seq 0 1 2 e01 e12).trans (read_edge f z a b e02).symm)).trans
    ((congr (congrArg C.seq u) (read_edge f z a' b' e12)).trans
      (((segment f z a' b').seq 0 1 2 e01 e12).trans (read_edge f z a' b' e02).symm)).symm

theorem upright_zero (i : Fin (m+1)) :
    upright f z (constAt 0) i = C.id ((f.app (z,constAt 0)).obj i) := by
  have h := read_edge f z (.id m) (constAt 0) (Fin.le_refl i)
  rw [at_id] at h
  exact h.trans ((f.app (z,constAt 0)).id i)

theorem upright_pull (a : Arrow k m) (b : Arrow l n) (i : Fin (k+1)) :
    upright f (W.pull a b z) (d.comp a) i = upright f z d (a i) := by
  have h := f.nat (.id 1) b (W.pull (.two (Fin.le_refl (a i))) (.id n) z,
    Arrow.two (Fin.zero_le (d (a i))))
  change f.app (W.pull (.id 1) b (W.pull _ _ z), _) = _ at h
  rw [W.comp] at h
  unfold upright segment
  rw [W.comp, a.select]
  exact congrArg (fun y : C.String 1 => y.mor 0 1 (by decide)) h

end Cylinder
end RSTT.Simplicial.Transfer.NerveYoneda
