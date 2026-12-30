import Std

/-!
# Two simplicial directions

Horizontal simplices describe directed cells. The vertical action remains
present throughout the experiment, including after restriction to objects.
-/
namespace ModalFin

universe u v w t

/-- An explicit pair of inverse functions, with potentially different sizes. -/
structure Iso (X : Type u) (Y : Type v) where
  toFun : X → Y
  invFun : Y → X
  left : ∀ x, invFun (toFun x) = x
  right : ∀ y, toFun (invFun y) = y

def Iso.refl (X : Type u) : Iso X X := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def Iso.symm {X : Type u} {Y : Type v} (e : Iso X Y) : Iso Y X :=
  ⟨e.invFun, e.toFun, e.right, e.left⟩

def Iso.thenIso {X : Type u} {Y : Type v} {Z : Type w} (e : Iso X Y) (d : Iso Y Z) :
    Iso X Z where
  toFun x := d.toFun (e.toFun x)
  invFun z := e.invFun (d.invFun z)
  left x := by rw [d.left, e.left]
  right z := by rw [e.right, d.right]

abbrev V (n : Nat) := Fin (n+1)

structure Ord (n m : Nat) where
  atV : V n → V m
  mono : ∀ {i j}, i ≤ j → atV i ≤ atV j

namespace Ord

variable {k l m n : Nat}

@[ext] theorem ext {a b : Ord n m} (h : ∀ i, a.atV i = b.atV i) : a = b := by
  have p : a.atV = b.atV := funext h
  cases a; cases b
  cases p
  rfl

def id (n : Nat) : Ord n n := ⟨fun i => i, fun p => p⟩
def comp (a : Ord n m) (b : Ord m k) : Ord n k :=
  ⟨fun i => b.atV (a.atV i), fun p => b.mono (a.mono p)⟩
def const (i : V m) : Ord n m := ⟨fun _ => i, fun _ => Fin.le_refl _⟩

theorem terminal (a b : Ord n 0) : a = b := by
  apply ext; intro i; apply Fin.ext; have := (a.atV i).isLt; have := (b.atV i).isLt; omega

end Ord

structure Stage where
  h : Nat
  v : Nat

namespace Stage

abbrev zero (i : Stage) : Stage := ⟨0, i.v⟩

structure Arr (i j : Stage) where
  h : Ord i.h j.h
  v : Ord i.v j.v

def ident (i : Stage) : Arr i i := ⟨.id _, .id _⟩

variable {i j k l : Stage}

def Arr.comp (a : Arr i j) (b : Arr j k) : Arr i k := ⟨a.h.comp b.h, a.v.comp b.v⟩
def Arr.zero (a : Arr i j) : Arr i.zero j.zero := ⟨.id 0, a.v⟩
def vertex (i : Stage) (r : V i.h) : Arr i.zero i := ⟨.const r, .id _⟩
def erase (i : Stage) : Arr i i.zero := ⟨.const 0, .id _⟩

theorem at_zero (i : Stage) (r : V 0) : vertex i.zero r = ident i.zero := by
  exact congrArg (fun f => Arr.mk (i := i.zero) (j := i.zero) f (.id _))
    (Ord.terminal _ _)

end Stage

open Stage

structure Ctx where
  cell : Stage → Type u
  res : {i j : Stage} → Arr i j → cell j → cell i
  id_res : ∀ {i} (x : cell i), res (ident i) x = x
  comp_res : ∀ {i j k} (f : Arr i j) (g : Arr j k) (x : cell k),
    res f (res g x) = res (f.comp g) x

namespace Ctx

variable {X : Ctx.{u}} {Y : Ctx.{v}} {Z : Ctx.{w}} {W : Ctx.{t}}

structure Sub (X : Ctx.{u}) (Y : Ctx.{v}) where
  app : (i : Stage) → X.cell i → Y.cell i
  natural : ∀ {i j} (f : Arr i j) (x : X.cell j), Y.res f (app j x) = app i (X.res f x)

@[ext] theorem Sub.ext {f g : Sub X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have p : f.app = g.app := funext fun i => funext (h i)
  cases f; cases g
  cases p
  rfl

def identity (X : Ctx.{u}) : Sub X X := ⟨fun _ x => x, fun _ _ => rfl⟩

def Sub.thenSub (f : Sub X Y) (g : Sub Y Z) : Sub X Z where
  app i x := g.app i (f.app i x)
  natural a x := by rw [g.natural, f.natural]

theorem Sub.assoc (f : Sub X Y) (g : Sub Y Z) (h : Sub Z W) :
    (f.thenSub g).thenSub h = f.thenSub (g.thenSub h) := rfl

def prod (X : Ctx.{u}) (Y : Ctx.{v}) : Ctx.{max u v} where
  cell i := X.cell i × Y.cell i
  res f p := (X.res f p.1, Y.res f p.2)
  id_res _ := Prod.ext (X.id_res _) (Y.id_res _)
  comp_res _ _ _ := Prod.ext (X.comp_res _ _ _) (Y.comp_res _ _ _)

def const (A : Type u) : Ctx.{u} where
  cell _ := A
  res _ x := x
  id_res _ := rfl
  comp_res _ _ _ := rfl

def interval : Ctx.{0} where
  cell i := Ord i.h 1
  res f g := f.h.comp g
  id_res _ := rfl
  comp_res _ _ _ := rfl

end Ctx
end ModalFin
