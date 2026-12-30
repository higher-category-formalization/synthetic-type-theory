import FamilyTransfer.NerveYoneda.Elements

/-!
# Pointwise description of covariant transport

The interval lift of a section at a given simplex acts by the vertical
arrow at its first vertex. This formula works over varying parameters.
-/
namespace RSTT.Simplicial.Transfer.NerveYoneda
open Double Geometric Geometric.Nerves
universe u v r s w t

open Families Cylinder
namespace Family

variable {C : Cat.{u,v}} {F : Family.{u,v,w} C} {W : Double.{r}} {m n k l : Nat}

private theorem along {x y : F.String m} {s t : C.String n}
    (f : Between C (x.1.obj 0) (s.obj 0)) (g : Between C (y.1.obj 0) (t.obj 0))
    (e : x = y) (d : s = t) (h : f.mor = g.mor) :
    (Sigma.mk s (F.map f x.2) : F.String n) = Sigma.mk t (F.map g y.2) := by
  cases e; cases d; cases Between.ext h; rfl

variable (f : Hom (prod W intervalObject) C.object)
  (a : Sec F.π (f.comp (pinAt W 0)))

def liftAt (z : W.level m n) (d : Arrow m 1) : F.String m :=
  ⟨f.app (z,d), F.map (vertical f z d 0) (value a z)⟩

theorem liftAt_pull (z : W.level m n) (d : Arrow m 1) (b : Arrow k m) (c : Arrow l n) :
    liftAt f a (W.pull b c z) (d.comp b) = pull b (liftAt f a z d) := by
  let i := b 0
  let q := Fin.zero_le i
  let bot := edge (f.app (z,constAt 0)) q
  let top := edge (f.app (z,d)) q
  have e := a.map.nat b c z
  rw [unpack, unpack a z] at e
  have e' := along (F := F) (n := k)
    (x := ⟨f.app (W.pull b c z,constAt 0), value a (W.pull b c z)⟩)
    (y := ⟨(f.app (z,constAt 0)).pull b, F.map bot (value a z)⟩)
    (s := f.app (W.pull b c z,d.comp b)) (t := (f.app (z,d)).pull b)
    (vertical f (W.pull b c z) (d.comp b) 0) (vertical f z d i)
    e (f.nat b c (z,d)) (upright_pull f z d b c 0)
  have ladder : F.map (vertical f z d i) (F.map bot (value a z)) =
      F.map top (F.map (vertical f z d 0) (value a z)) :=
    (F.seq bot _ _).symm.trans
      ((congrArg (fun g => F.map g (value a z)) (square f z d q).symm).trans (F.seq _ top _))
  exact e'.trans (congrArg (fun x => Sigma.mk ((f.app (z,d)).pull b) x) ladder)

def lift : Sec F.π f where
  map := ⟨fun t => liftAt f a t.1 t.2, fun b c t => liftAt_pull f a t.1 t.2 b c⟩
  lies := rfl

theorem lift_start : (lift f a).map.comp (pinAt W 0) = a.map := by
  apply Hom.ext
  intro m n z
  have eq := Between.ext (show (vertical f z (constAt 0) 0).mor =
    (Between.id ((f.app (z,constAt 0)).obj 0)).mor from upright_zero f z 0)
  have h := (congrArg (fun g => F.map g (value a z)) eq).trans (F.id _ _)
  exact (congrArg (fun x => Sigma.mk (f.app (z,constAt 0)) x) h).trans (unpack a z).symm

private theorem vertex_eq (s t : F.String m) (b : F.String 1)
    (e : pull (.vertex 0) b = pull (.vertex 0) s)
    (d : pull (.vertex 1) b = pull (.vertex 0) t)
    (g : Between C (s.1.obj 0) (t.1.obj 0)) (u : b.1.mor 0 1 (by decide) = g.mor) :
    t.2 = F.map g s.2 := by
  have same (z : F.String m) :
      pull (.vertex 0) z = Sigma.mk (z.1.pull (.vertex 0)) z.2 :=
    congrArg (fun a => Sigma.mk (z.1.pull (.vertex 0)) a)
      ((congrArg (fun k => F.map k z.2) (edge_id z.1 0)).trans (F.id _ _))
  have h : pull (.vertex 0) b = Sigma.mk (b.1.pull (.vertex 0)) b.2 :=
    congrArg (fun a => Sigma.mk (b.1.pull (.vertex 0)) a)
      ((congrArg (fun k => F.map k b.2) (edge_id b.1 0)).trans (F.id _ _))
  have a := h.symm.trans (e.trans (same s))
  have c := d.trans (same t)
  have result := along (F := F) (n := 0)
    (x := ⟨b.1.pull (.vertex 0), b.2⟩) (y := ⟨s.1.pull (.vertex 0),s.2⟩)
    (s := b.1.pull (.vertex 1)) (t := t.1.pull (.vertex 0)) (edge b.1 (Fin.zero_le 1))
    g a (Sigma.mk.inj c).1 u
  exact eq_of_heq (Sigma.mk.inj (c.symm.trans result)).2

theorem lift_unique (b : Sec F.π f) (h : b.map.comp (pinAt W 0) = a.map) :
    b = lift f a := by
  apply Sec.ext
  apply Hom.ext
  intro m n z
  obtain ⟨z,d⟩ := z
  change Arrow m 1 at d
  let p := Arrow.two (Fin.le_refl (0 : Fin (m+1)))
  let q := Arrow.two (Fin.zero_le (d 0))
  let t := b.map.app (W.pull p (.id n) z,q)
  have e : pull (.vertex 0) t = pull (.vertex 0) (a.map.app z) := by
    have b0 := b.map.nat (.vertex 0) (.id n) (W.pull p (.id n) z,q)
    change b.map.app (W.pull _ _ (W.pull p (.id n) z),_) = _ at b0
    rw [W.comp] at b0
    exact b0.symm.trans ((Hom.at h (W.pull (.vertex 0) (.id n) z)).trans
      (a.map.nat (.vertex 0) (.id n) z))
  have e' : pull (.vertex 1) t = pull (.vertex 0) (b.map.app (z,d)) := by
    have b1 := b.map.nat (.vertex 1) (.id n) (W.pull p (.id n) z,q)
    change b.map.app (W.pull _ _ (W.pull p (.id n) z),_) = _ at b1
    rw [W.comp] at b1
    exact b1.symm.trans (b.map.nat (.vertex 0) (.id n) (z,d))
  rw [unpack a] at e
  have e'' := e'.trans (congrArg (pull (.vertex 0)) (unpack b (z,d)))
  have eq := vertex_eq _ _ t e e'' (vertical f z d 0)
    (congrArg (fun g => upright g z d 0) b.lies)
  exact (unpack b (z,d)).trans (congrArg (fun x => Sigma.mk (f.app (z,d)) x) eq)

def starts (F : Family.{u,v,w} C) :
    StartLift.{max u v w, max u v, r} F.π where
  lift _ f a h := (lift f (F := F) ⟨a,h⟩).map
  over _ f a h := (lift f (F := F) ⟨a,h⟩).lies
  start _ f a h := lift_start f (F := F) ⟨a,h⟩
  unique _ f a h b hb ha := congrArg Sec.map (lift_unique f (F := F) ⟨a,h⟩ ⟨b,hb⟩ ha)

def transport : Sec F.π (f.comp (pinAt W 1)) := (lift f a).pull (pinAt W 1)

theorem lift_value (z : W.level m n) (d : Arrow m 1) :
    value (lift f a) (z,d) = F.map (vertical f z d 0) (value a z) :=
  unpack_value _ _ rfl

theorem transport_value (z : W.level m n) :
    value (transport f a) z = F.map (vertical f z (constAt 1) 0) (value a z) :=
  unpack_value _ _ rfl

end Family
end RSTT.Simplicial.Transfer.NerveYoneda
