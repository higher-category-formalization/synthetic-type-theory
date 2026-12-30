import Simplicial.Composition

/-!
# The one- and two-dimensional data of a nerve

Every composable pair supplies a triangle, hence a parametrized
horn in degree (0,0). A map of nerves has determined values on
all edges and vertices, including degenerate ones.
-/
namespace RSTT.Simplicial.Transfer.Geometric.Nerves
open Double Cat
universe u v w r
variable {C : Cat.{u,v}} {D : Cat.{w,r}} {m n : Nat}

private def nodes (C : Cat) (f g : C.Mor) (i : Fin 3) : C.Obj :=
  if i = 0 then C.src f else if i = 1 then C.src g else C.tgt g

private def seg (C : Cat) (f g : C.Mor) (i j : Fin 3) : C.Mor :=
  if i = j then C.id (nodes C f g i) else
    if i = 0 then if j = 1 then f else C.seq f g else g

private theorem ordered {i j : Fin 3} (h : i ≤ j) (e : i ≠ j) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) := by
  by_cases a : i = 0
  · by_cases b : j = 1
    · exact .inl ⟨a,b⟩
    · exact .inr (.inr ⟨a, by omega⟩)
  · exact .inr (.inl ⟨by omega, by omega⟩)

private theorem three {i j k : Fin 3} (h : i ≤ j) (e : j ≤ k) (a : i ≠ j) (b : j ≠ k) :
    i = 0 ∧ j = 1 ∧ k = 2 := ⟨by omega, by omega, by omega⟩

private theorem source {f g : C.Mor} (p : C.tgt f = C.src g)
    (i j : Fin 3) (h : i ≤ j) : C.src (seg C f g i j) = nodes C f g i := by
  by_cases e : i = j
  · rw [seg, ite_eq_left e, C.src_id]
  rcases ordered h e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · rfl
  · exact C.first f g p

private theorem target {f g : C.Mor} (p : C.tgt f = C.src g)
    (i j : Fin 3) (h : i ≤ j) : C.tgt (seg C f g i j) = nodes C f g j := by
  by_cases e : i = j
  · rw [seg, ite_eq_left e, C.tgt_id, e]
  rcases ordered h e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact p
  · rfl
  · exact C.last f g p

def triangle (C : Cat.{u,v}) (f g : C.Mor) (p : C.tgt f = C.src g) : C.String 2 where
  obj := nodes C f g
  mor i j _ := seg C f g i j
  src := source p
  tgt := target p
  id i := ite_eq_left rfl
  seq i j k h e := by
    by_cases a : i = j
    · subst j
      have u : seg C f g i i = C.id (nodes C f g i) := ite_eq_left rfl
      rw [u, ← source p i k e, C.left]
    by_cases b : j = k
    · subst k
      have u : seg C f g j j = C.id (nodes C f g j) := ite_eq_left rfl
      rw [u, ← target p i j h, C.right]
    obtain ⟨rfl,rfl,rfl⟩ := three h e a b
    rfl

def arrow (C : Cat.{u,v}) (f : C.Mor) : C.String 1 :=
  (triangle C f (C.id (C.tgt f)) (C.src_id _).symm).pull e01

def node (C : Cat.{u,v}) (x : C.Obj) : C.String 0 where
  obj _ := x
  mor _ _ _ := C.id x
  src _ _ _ := C.src_id x
  tgt _ _ _ := C.tgt_id x
  id _ := rfl
  seq _ _ _ _ _ := by
    have h := C.left (C.id x)
    rw [C.src_id] at h
    exact h

theorem node_ext {a b : C.String 0} (p : a.obj 0 = b.obj 0) : a = b := by
  apply Cat.String.ext
  · intro i
    have : i = 0 := by omega
    subst i
    exact p
  · intro i j h
    have : i = 0 := by omega
    have : j = 0 := by omega
    subst i j
    rw [a.id,b.id,p]

theorem arrow_ext {a b : C.String 1}
    (p : a.mor 0 1 (by decide) = b.mor 0 1 (by decide)) : a = b := by
  have obj (i : Fin 2) : a.obj i = b.obj i := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [← a.src 0 1 (by decide), ← b.src 0 1 (by decide), p]
    · rw [← a.tgt 0 1 (by decide), ← b.tgt 0 1 (by decide), p]
  apply Cat.String.ext obj
  intro i j h
  by_cases e : i = j
  · subst j
    rw [a.id,b.id,obj]
  obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 1 :=
    (show ∀ i j : Fin 2, i ≤ j → i ≠ j → i = 0 ∧ j = 1 by decide) i j h e
  exact p

variable (F : Hom C.object D.object)

def mapObj (x : C.Obj) := (F.app (n := 0) (node C x)).obj 0
def mapMor (f : C.Mor) := (F.app (n := 0) (arrow C f)).mor 0 1 (by decide)

theorem readObj (a : C.object.level m n) (i : Fin (m+1)) :
    mapObj F (a.obj i) = (F.app a).obj i := by
  have e : node C (a.obj i) = a.pull (.vertex i) := node_ext rfl
  exact congrArg (fun y : D.String 0 => y.obj 0)
    ((congrArg (F.app (n := 0)) e).trans (F.nat (.vertex i) (.vertex 0) a))

theorem readMor (a : C.object.level m n) (i j : Fin (m+1)) (p : i ≤ j) :
    mapMor F (a.mor i j p) = (F.app a).mor i j p := by
  have e : arrow C (a.mor i j p) = a.pull (.two p) := arrow_ext rfl
  exact congrArg (fun y : D.String 1 => y.mor 0 1 (by decide))
    ((congrArg (F.app (n := 0)) e).trans (F.nat (.two p) (.vertex 0) a))

theorem map_src (f : C.Mor) : D.src (mapMor F f) = mapObj F (C.src f) :=
  ((F.app (n := 0) (arrow C f)).src 0 1 _).trans
    (readObj F (n := 0) (arrow C f) 0).symm

theorem map_tgt (f : C.Mor) : D.tgt (mapMor F f) = mapObj F (C.tgt f) :=
  ((F.app (n := 0) (arrow C f)).tgt 0 1 _).trans
    ((readObj F (n := 0) (arrow C f) 1).symm.trans (congrArg (mapObj F) (C.src_id _)))

theorem map_id (x : C.Obj) : mapMor F (C.id x) = D.id (mapObj F x) :=
  (readMor F (n := 0) (node C x) 0 0 (Fin.le_refl 0)).trans
    ((F.app (n := 0) (node C x)).id 0)

def input (C : Cat.{u,v}) (f g : C.Mor) (p : C.tgt f = C.src g) :
    (C.diagrams (shape (simplex 2))).level 0 0 where
  app z := (triangle C f g p).pull (Simplex.decode z.2)
  nat a _ z := congrArg (triangle C f g p).pull (Simplex.decode_nat z.2 a)

def hornInput (C : Cat.{u,v}) (f g : C.Mor) (p : C.tgt f = C.src g) :
    (C.diagrams (shape horn₂₁)).level 0 0 :=
  (rs55 C.object).app (input C f g p)

theorem read_bottom (f g : C.Mor) (p : C.tgt f = C.src g) :
    edge (hornInput C f g p) (pin 0) (.id 0) bottom = f :=
  (edge_eq (input C f g p) 0 (.id 0) _ (show (0 : Fin 3) ≤ 1 by decide) bottom_eq).trans rfl

theorem read_right (f g : C.Mor) (p : C.tgt f = C.src g) :
    edge (hornInput C f g p) (pin 0) (.id 0) Transfer.right = g :=
  (edge_eq (input C f g p) 0 (.id 0) _ (show (1 : Fin 3) ≤ 2 by decide) right_eq).trans rfl

end RSTT.Simplicial.Transfer.Geometric.Nerves
