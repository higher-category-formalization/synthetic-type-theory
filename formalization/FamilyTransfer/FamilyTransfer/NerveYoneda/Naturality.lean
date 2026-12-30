import FamilyTransfer.NerveYoneda.Transport

/-!
# Maps of element displays are exactly natural transformations

No naturality premise is attached to a map of displays. It follows by
restricting its value on the lifted edge to the two endpoints. Agreement at
the first vertex suffices for the comparison at every bidegree.
-/
namespace RSTT.Simplicial.Transfer.NerveYoneda
open Double Geometric Geometric.Nerves
universe u v r s w t

open Families
namespace Family
variable {C : Cat.{u,v}} {F : Family.{u,v,w} C} {G : Family.{u,v,t} C}
  {H : Family.{u,v,s} C} {W : Double.{r}} {m n k l : Nat}

def realize (g : NatMap F G) : Sec G.π F.π where
  map := {
    app z := ⟨z.1, g.app (z.1.obj 0) z.2⟩
    nat b _ z := congrArg (fun y => Sigma.mk (z.1.pull b) y)
      (g.natural (edge z.1 (Fin.zero_le (b 0))) z.2).symm }
  lies := rfl

theorem realize_id (F : Family C) : (realize (NatMap.id F)).map = Hom.id F.total := rfl

theorem realize_seq (f : NatMap F G) (g : NatMap G H) :
    (realize (f.seq g)).map = (realize g).map.comp (realize f).map := rfl

def onFiber (g : Sec G.π F.π) (x : C.Obj) (a : F.obj x) : G.obj x :=
  value g (m := 0) (n := 0) ⟨node C x, a⟩

theorem onFiber_node (g : Sec G.π F.π) (x : C.Obj) (a : F.obj x) :
    g.map.app (m := 0) (n := 0) ⟨node C x, a⟩ = Sigma.mk (node C x) (onFiber g x a) :=
  unpack g _

private theorem node_at (g : Sec G.π F.π) (s : C.String 0) (a : F.obj (s.obj 0)) :
    g.map.app (m := 0) (n := 0) ⟨s,a⟩ = Sigma.mk s (onFiber g _ a) := by
  suffices ∀ (t : C.String 0), node C (s.obj 0) = t → ∀ b : F.obj (t.obj 0),
      g.map.app (m := 0) (n := 0) ⟨t,b⟩ = Sigma.mk t (onFiber g _ b) from
    this s (node_ext rfl) a
  intro t h b
  subst t
  exact onFiber_node g _ _

theorem pull_first (s : C.String m) (a : F.obj (s.obj 0)) :
    pull (F := F) (.vertex 0) ⟨s,a⟩ = Sigma.mk (s.pull (.vertex 0)) a :=
  congrArg (fun y => Sigma.mk (s.pull (.vertex 0)) y)
    ((congrArg (fun e => F.map e a) (edge_id s 0)).trans (F.id _ _))

theorem onFiber_all (g : Sec G.π F.π) (z : F.total.level m n) :
    g.map.app z = Sigma.mk z.1 (onFiber g (z.1.obj 0) z.2) := by
  apply initial (Hom.at g.lies z)
  have e := g.map.nat (.vertex 0) (.vertex 0) z
  exact e.symm.trans ((congrArg (g.map.app (m := 0) (n := 0)) (pull_first (F := F) z.1 z.2)).trans
    ((node_at g _ _).trans (pull_first (F := G) _ _).symm))

private theorem natural_on_edge (g : Sec G.π F.π) (s : C.String 1) (a : F.obj (s.obj 0)) :
    G.map (edge s (Fin.zero_le 1)) (onFiber g _ a) =
      onFiber g _ (F.map (edge s (Fin.zero_le 1)) a) := by
  let z : F.total.level 1 0 := ⟨s,a⟩
  have e := g.map.nat (.vertex 1) (.id 0) z
  rw [onFiber_all, onFiber_all g z] at e
  exact eq_of_heq (Sigma.mk.inj e.symm).2

private theorem natural_match (g : Sec G.π F.π) {x y x' y' : C.Obj}
    (f : Between C x y) (k : Between C x' y') (h : f.mor = k.mor)
    (n : ∀ a, G.map f (onFiber g _ a) = onFiber g _ (F.map f a)) :
    ∀ a, G.map k (onFiber g _ a) = onFiber g _ (F.map k a) := by
  obtain ⟨f,rfl,rfl⟩ := f
  obtain ⟨k,rfl,rfl⟩ := k
  change f = k at h
  subst k
  exact n

def read (g : Sec G.π F.π) : NatMap F G where
  app := onFiber g
  natural f := natural_match g (edge (arrow C f.mor) (Fin.zero_le 1)) f rfl
    (natural_on_edge g _)

theorem read_realize (g : NatMap F G) : read (realize g) = g :=
  NatMap.ext fun x a => unpack_value (realize g) (m := 0) (n := 0) ⟨node C x, a⟩ rfl

theorem realize_read (g : Sec G.π F.π) : realize (read g) = g :=
  Sec.ext (Hom.ext fun z => (onFiber_all g z).symm)

def act {b : Hom W C.object} (g : Sec G.π F.π) (s : Sec F.π b) : Sec G.π b :=
  ⟨g.map.comp s.map, (congrArg (fun f => Hom.comp f s.map) g.lies).trans s.lies⟩

/-- Transport commutes with maps of families at every parameter. -/
theorem transport_map (g : Sec G.π F.π) (f : Hom (prod W intervalObject) C.object)
    (a : Sec F.π (f.comp (pinAt W 0))) :
    transport f (act g a) = act g (transport f a) := by
  have e : act g (lift f a) = lift f (act g a) := by
    apply lift_unique
    exact congrArg (Hom.comp g.map) (lift_start f a)
  exact congrArg (fun t => Sec.pull t (pinAt W 1)) e.symm

end Family
end RSTT.Simplicial.Transfer.NerveYoneda
