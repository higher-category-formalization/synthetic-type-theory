import FamilyTransfer.NerveYoneda.Recognition

/-!
# Families of sets and their categories of elements

Using typed homs avoids any need to decide when untyped arrows compose.
An m-simplex in the total nerve is a string of m arrows in the base and
one element at its initial vertex. Reindexing a simplex changes the
initial vertex by applying a map of the family.
-/
namespace RSTT.Simplicial.Transfer.NerveYoneda
open Double Geometric Geometric.Nerves
universe u v r s w t


structure Family (C : Cat.{u,v}) where
  obj : C.Obj → Type w
  map : ∀ {x y}, Between C x y → obj x → obj y
  id : ∀ x (a : obj x), map (.id x) a = a
  seq : ∀ {x y z} (f : Between C x y) (g : Between C y z) a, map (f.seq g) a = map g (map f a)

variable {C : Cat.{u,v}} {F : Family.{u,v,w} C} {G : Family.{u,v,t} C}
  {W : Double.{r}} {m n k l : Nat}

namespace Family

structure NatMap (F : Family.{u,v,w} C) (G : Family.{u,v,t} C) where
  app : ∀ x, F.obj x → G.obj x
  natural : ∀ {x y} (f : Between C x y) a, G.map f (app x a) = app y (F.map f a)

@[ext] theorem NatMap.ext {f g : NatMap F G} (e : ∀ x a, f.app x a = g.app x a) : f = g := by
  have h : f.app = g.app := by funext x a; exact e x a
  cases f; cases g; cases h; rfl

def NatMap.id (F : Family C) : NatMap F F := ⟨fun _ a => a, fun _ _ => rfl⟩

def NatMap.seq {H : Family.{u,v,s} C} (f : NatMap F G) (g : NatMap G H) : NatMap F H where
  app x a := g.app x (f.app x a)
  natural e a := by rw [g.natural, f.natural]

abbrev Element (F : Family C) := Σ x, F.obj x

structure Maps (a b : F.Element) where
  base : Between C a.1 b.1
  acts : F.map base a.2 = b.2

namespace Maps
variable {a b c d : F.Element}

@[ext] theorem ext {f g : Maps a b} (e : f.base = g.base) : f = g := by
  cases f; cases g; cases e; rfl

def id (a : F.Element) : Maps a a := ⟨.id a.1, F.id _ _⟩

def seq (f : Maps a b) (g : Maps b c) : Maps a c :=
  ⟨f.base.seq g.base, by rw [F.seq, f.acts, g.acts]⟩

theorem left (f : Maps a b) : (id a).seq f = f := ext (Between.left _)

theorem right (f : Maps a b) : f.seq (id b) = f := ext (Between.right _)

theorem assoc (f : Maps a b) (g : Maps b c) (h : Maps c d) :
    (f.seq g).seq h = f.seq (g.seq h) := ext (Between.assoc _ _ _)

def lift (a : F.Element) {y} (f : Between C a.1 y) : Maps a ⟨y,F.map f a.2⟩ :=
  ⟨f, rfl⟩

theorem unique {y} (f : Between C a.1 y) (b : F.obj y)
    (g : Maps a ⟨y,b⟩) (h : g.base = f) : b = F.map f a.2 :=
  g.acts.symm.trans (congrArg (fun k => F.map k a.2) h)

end Maps

abbrev String (F : Family C) (m : Nat) := Σ s : C.String m, F.obj (s.obj 0)

def pull (a : Arrow k m) (z : F.String m) : F.String k :=
  ⟨z.1.pull a, F.map (edge z.1 (Fin.zero_le (a 0))) z.2⟩

theorem pull_id (z : F.String m) : pull (.id m) z = z := by
  have e := F.id _ z.2
  rw [← edge_id z.1 0] at e
  exact congrArg (fun a => Sigma.mk z.1 a) e

theorem pull_comp (a : Arrow k m) (b : Arrow l k) (z : F.String m) :
    pull b (pull a z) = pull (a.comp b) z := by
  let f := edge z.1 (Fin.zero_le (a 0))
  let g := edge z.1 (a.mono (Fin.zero_le (b 0)))
  have h := (F.seq f g z.2).symm.trans
    (congrArg (fun k => F.map k z.2) (edge_seq z.1 (Fin.zero_le (a 0)) (a.mono (Fin.zero_le (b 0)))))
  exact congrArg (fun x => Sigma.mk (z.1.pull (a.comp b)) x) h

def total (F : Family C) : Double where
  level m _ := F.String m
  pull a _ := pull a
  id := pull_id
  comp a _ b _ := pull_comp a b

def π (F : Family C) : Hom F.total C.object where
  app z := z.1
  nat _ _ _ := rfl

def vertex (z : F.String m) (i : Fin (m+1)) : F.Element :=
  ⟨z.1.obj i, F.map (edge z.1 (Fin.zero_le i)) z.2⟩

def arrowOf (z : F.String m) {i j : Fin (m+1)} (h : i ≤ j) :
    Maps (vertex z i) (vertex z j) :=
  ⟨edge z.1 h, by
    exact (F.seq (edge z.1 (Fin.zero_le i)) (edge z.1 h) z.2).symm.trans
      (congrArg (fun k => F.map k z.2) (edge_seq z.1 (Fin.zero_le i) h))⟩

/-- Every lift of a fixed base string is determined by the initial vertex. -/
theorem initial {x y : F.String m} (h : x.1 = y.1)
    (e : pull (.vertex 0) x = pull (.vertex 0) y) : x = y := by
  obtain ⟨s,a⟩ := x
  obtain ⟨t,b⟩ := y
  change s = t at h
  subst t
  have r : F.map (edge s (Fin.le_refl 0)) a = F.map (edge s (Fin.le_refl 0)) b :=
    eq_of_heq (Sigma.mk.inj e).2
  rw [edge_id, F.id, F.id] at r
  rw [r]

/-- Extract the fiber value of a section at a simplex of the parameter. -/
def value {f : Hom W C.object} (a : Families.Sec F.π f) (z : W.level m n) :
    F.obj ((f.app z).obj 0) :=
  Eq.rec (motive := fun t _ => F.obj (t.obj 0)) (a.map.app z).2
    (show (a.map.app z).1 = f.app z from Hom.at a.lies z)

theorem unpack {f : Hom W C.object} (a : Families.Sec F.π f) (z : W.level m n) :
    a.map.app z = Sigma.mk (f.app z) (value a z) := by
  suffices ∀ (x : F.String m) (t : C.String m) (h : x.1 = t),
      x = Sigma.mk t (Eq.rec (motive := fun t _ => F.obj (t.obj 0)) x.2 h) from
    this _ _ (Hom.at a.lies z)
  intro x t h
  cases h
  rfl

theorem unpack_value {f : Hom W C.object} (a : Families.Sec F.π f)
    (z : W.level m n) {x : F.obj ((f.app z).obj 0)} (e : a.map.app z = Sigma.mk (f.app z) x) :
    value a z = x :=
  eq_of_heq (Sigma.mk.inj ((unpack a z).symm.trans e)).2

end Family
end RSTT.Simplicial.Transfer.NerveYoneda
