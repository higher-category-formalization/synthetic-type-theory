import ModalFin.Full

/-!
# Object restrictions of classifying diagrams

The (n,m)-cells are functors [n] × indiscrete([m]) → C. The vertical
direction therefore includes permutations and their coherent ladders.
-/
namespace ModalFin
open Stage
universe u v w

structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type v
  one : ∀ x, Hom x x
  seq : {x y z : Obj} → Hom x y → Hom y z → Hom x z
  left : ∀ {x y} (f : Hom x y), seq (one x) f = f
  right : ∀ {x y} (f : Hom x y), seq f (one y) = f
  assoc : ∀ {x y z t} (f : Hom x y) (g : Hom y z) (h : Hom z t),
    seq (seq f g) h = seq f (seq g h)

abbrev Index (i : Stage) := V i.h × V i.v

def Stage.Arr.index {i j : Stage} (f : Arr i j) (a : Index i) : Index j :=
  ⟨f.h.atV a.1, f.v.atV a.2⟩

namespace Cat

structure Grid (C : Cat.{u,v}) (i : Stage) where
  obj : Index i → C.Obj
  map : (a b : Index i) → a.1 ≤ b.1 → C.Hom (obj a) (obj b)
  unit : ∀ a, map a a (Fin.le_refl _) = C.one (obj a)
  mul : ∀ a b c (p : a.1 ≤ b.1) (q : b.1 ≤ c.1),
    C.seq (map a b p) (map b c q) = map a c (Fin.le_trans p q)

variable {C : Cat.{u,v}} {i j k : Stage}

def Grid.pull (D : C.Grid j) (a : Arr i j) : C.Grid i where
  obj x := D.obj (a.index x)
  map _ _ p := D.map _ _ (a.h.mono p)
  unit _ := D.unit _
  mul _ _ _ _ _ := D.mul _ _ _ _ _

abbrev nerve (C : Cat.{u,v}) : Ctx.{max u v} where
  cell := Grid C
  res f D := D.pull f
  id_res _ := rfl
  comp_res _ _ _ := rfl

def Grid.constant (i : Stage) (x : C.Obj) : C.Grid i where
  obj _ := x
  map _ _ _ := C.one _
  unit _ := rfl
  mul _ _ _ _ _ := C.left _

structure Inverse {x y : C.Obj} (f : C.Hom x y) where
  back : C.Hom y x
  left : C.seq f back = C.one x
  right : C.seq back f = C.one y

def Grid.vertical (D : C.Grid i) (r : V i.h) (p q : V i.v) :
    Inverse (C := C) (D.map (r,p) (r,q) (Fin.le_refl _)) where
  back := D.map (r,q) (r,p) (Fin.le_refl _)
  left := (D.mul _ _ _ _ _).trans (D.unit _)
  right := (D.mul _ _ _ _ _).trans (D.unit _)

def Grid.edge (x y : C.Obj) (f : C.Hom x y) : C.Grid ⟨1,0⟩ where
  obj p := match p.1 with
    | 0 => x
    | 1 => y
  map a b h := by
    rcases a with ⟨i, _⟩
    rcases b with ⟨j, _⟩
    match i, j with
    | 0, 0 => exact C.one x
    | 0, 1 => exact f
    | 1, 0 => exact False.elim ((show ¬ (1 : Fin 2) ≤ 0 by decide) h)
    | 1, 1 => exact C.one y
  unit a := by
    rcases a with ⟨i, _⟩
    match i with | 0 => rfl | 1 => rfl
  mul a b c p q := by
    rcases a with ⟨i, _⟩
    rcases b with ⟨j, _⟩
    rcases c with ⟨k, _⟩
    match i, j, k with
    | 0, 0, 0 | 0, 0, 1 | 1, 1, 1 => exact C.left _
    | 0, 1, 1 => exact C.right _
    | 1, 0, 0 | 1, 0, 1 => exact False.elim ((show ¬ (1 : Fin 2) ≤ 0 by decide) p)
    | 0, 1, 0 | 1, 1, 0 => exact False.elim ((show ¬ (1 : Fin 2) ≤ 0 by decide) q)

variable (P : C.Obj → Prop)

/-- The predicate only sees objects at horizontal degree zero. -/
def admissible (C : Cat.{u,v}) (P : C.Obj → Prop) : C.nerve.flat.Pred where
  holds _ D := ∀ v, P (D.obj (0, v))
  stable {_ _} a {_} h v := h (a.v.atV v)

abbrev selected (C : Cat.{u,v}) (P : C.Obj → Prop) :=
  Ctx.Pred.byVertices (C.admissible P)

theorem selected_iff (D : C.Grid i) :
    (C.selected P).holds i D ↔ ∀ a, P (D.obj a) :=
  ⟨fun h a => h a.1 a.2, fun h r v => h (r, v)⟩

def restrict (C : Cat.{u,v}) (P : C.Obj → Prop) : Cat.{u,v} where
  Obj := {x : C.Obj // P x}
  Hom x y := C.Hom x.val y.val
  one _ := C.one _
  seq f g := C.seq f g
  left f := C.left f
  right f := C.right f
  assoc f g h := C.assoc f g h

/-- Comparison with the classifying diagram of the external full subcategory. -/
def includeGrid : Ctx.Sub (C.restrict P).nerve (C.selected P).cut where
  app _ D :=
    ⟨{ obj := fun a => (D.obj a).val
       map := D.map
       unit := D.unit
       mul := D.mul }, fun r v => (D.obj (r, v)).property⟩
  natural _ _ := rfl

def restrictGrid : Ctx.Sub (C.selected P).cut (C.restrict P).nerve where
  app _ D :=
    { obj := fun a => ⟨D.val.obj a, (selected_iff P D.val).mp D.property a⟩
      map := D.val.map
      unit := D.val.unit
      mul := D.val.mul }
  natural _ _ := rfl

theorem restrict_include :
    (restrictGrid P).thenSub (includeGrid P) = Ctx.identity (C.selected P).cut := rfl

theorem include_restrict :
    (includeGrid P).thenSub (restrictGrid P) = Ctx.identity (C.restrict P).nerve := rfl

end Cat
end ModalFin
