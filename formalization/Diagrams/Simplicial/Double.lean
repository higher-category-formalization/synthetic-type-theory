import Simplicial.Boundary

/-!
# Bisimplicial sets and representables

Horizontal simplices encode the categorical direction. In this
experiment the shape K is embedded constantly in the vertical direction,
equivalently as K ⊠ Δ[0].
-/
namespace RSTT.Simplicial.Transfer

universe u v w x

structure Double where
  level : Nat → Nat → Type u
  pull : ∀ {k l m n}, Arrow k m → Arrow l n → level m n → level k l
  id : ∀ {m n} (z : level m n), pull (.id m) (.id n) z = z
  comp : ∀ {k l m n p q} (a : Arrow m p) (b : Arrow n q)
    (c : Arrow k m) (d : Arrow l n) (z : level p q),
    pull c d (pull a b z) = pull (a.comp c) (b.comp d) z

namespace Double

structure Hom (X : Double.{u}) (Y : Double.{v}) where
  app : ∀ {m n}, X.level m n → Y.level m n
  nat : ∀ {k l m n} (a : Arrow k m) (b : Arrow l n) (z : X.level m n),
    app (X.pull a b z) = Y.pull a b (app z)

variable {X : Double.{u}} {Y : Double.{v}} {Z : Double.{w}} {W : Double.{x}}
  {K : Space.{u}} {L : Space.{v}} {m n : Nat}

@[ext] theorem Hom.ext {f g : Hom X Y} (e : ∀ {m n} (z : X.level m n), f.app z = g.app z) :
    f = g := by
  have h : @f.app = @g.app := by funext m n z; exact e z
  cases f; cases g; cases h; rfl

def Hom.id (X : Double) : Hom X X := ⟨fun z => z, fun _ _ _ => rfl⟩

def Hom.comp (f : Hom Y Z) (g : Hom X Y) : Hom X Z where
  app z := f.app (g.app z)
  nat a b z := by rw [g.nat, f.nat]

structure Equiv (X : Double.{u}) (Y : Double.{v}) where
  hom : Hom X Y
  inv : Hom Y X
  left : ∀ {m n} (z : X.level m n), inv.app (hom.app z) = z
  right : ∀ {m n} (z : Y.level m n), hom.app (inv.app z) = z

structure Comparison {A : Double.{u}} {B : Double.{v}} {C : Double.{w}} {D : Double.{x}}
    (i : Hom A B) (j : Hom C D) where
  source : Equiv A C
  target : Equiv B D
  comm : ∀ {m n} (z : A.level m n), target.hom.app (i.app z) = j.app (source.hom.app z)

def Comparison.symm {i : Hom X Y} {j : Hom Z W} (e : Comparison i j) : Comparison j i where
  source := ⟨e.source.inv, e.source.hom, e.source.right, e.source.left⟩
  target := ⟨e.target.inv, e.target.hom, e.target.right, e.target.left⟩
  comm z := by
    change e.target.inv.app (j.app z) = i.app (e.source.inv.app z)
    have h := congrArg e.target.inv.app (e.comm (e.source.inv.app z))
    rw [e.target.left, e.source.right] at h
    exact h.symm

def Equiv.trans (a : Equiv X Y) (b : Equiv Y Z) : Equiv X Z where
  hom := b.hom.comp a.hom
  inv := a.inv.comp b.inv
  left z := by simp only [Hom.comp, b.left, a.left]
  right z := by simp only [Hom.comp, a.right, b.right]

def Comparison.trans {U V : Double} {i : Hom X Y} {j : Hom Z W} {k : Hom U V}
    (e : Comparison i j) (f : Comparison j k) : Comparison i k where
  source := e.source.trans f.source
  target := e.target.trans f.target
  comm z := (congrArg f.target.hom.app (e.comm z)).trans (f.comm _)

def prod (X : Double.{u}) (Y : Double.{v}) : Double where
  level m n := X.level m n × Y.level m n
  pull a b z := (X.pull a b z.1, Y.pull a b z.2)
  id z := by rw [X.id, Y.id]
  comp a b c d z := by rw [X.comp, Y.comp]

def tensor (f : Hom X Y) (g : Hom Z W) : Hom (prod X Z) (prod Y W) where
  app z := (f.app z.1, g.app z.2)
  nat a b z := Prod.ext (f.nat a b z.1) (g.nat a b z.2)

def box (K : Space.{u}) (L : Space.{v}) : Double where
  level m n := K.level m × L.level n
  pull a b z := (K.pull a z.1, L.pull b z.2)
  id z := by rw [K.id, L.id]
  comp a b c d z := by rw [K.comp, L.comp]

def rectangle (m n : Nat) := box (standard m) (standard n)

def post {p q : Nat} (a : Arrow m p) (b : Arrow n q) :
    Hom (rectangle m n) (rectangle p q) where
  app z := (a.comp z.1, b.comp z.2)
  nat _ _ _ := rfl

def top (m n : Nat) : (rectangle m n).level m n := (Arrow.id m, Arrow.id n)

def horiz (K : Space.{u}) : Double where
  level m _ := K.level m
  pull a _ z := K.pull a z
  id z := K.id z
  comp a _ c _ := K.comp a c

def horizontal (i : Map K L) : Hom (horiz K) (horiz L) :=
  ⟨i.app, fun a _ z => i.nat a z⟩

def forgetVertical (K : Space.{u}) : Equiv (box K (standard 0)) (horiz K) where
  hom := ⟨fun z => z.1, fun _ _ _ => rfl⟩
  inv := ⟨fun z => (z, ⟨fun _ => 0, fun _ => Fin.le_refl 0⟩), fun _ _ _ => rfl⟩
  left _ := Prod.ext rfl (Arrow.ext fun _ => (show ∀ i j : Fin 1, i = j by decide) _ _)
  right _ := rfl

def boxMap (i : Map K L) : Hom (box K (standard 0)) (box L (standard 0)) :=
  ⟨fun z => (i.app z.1, z.2), fun a _ z => Prod.ext (i.nat a z.1) rfl⟩

def compareBox (i : Map K L) : Comparison (boxMap i) (horizontal i) :=
  ⟨forgetVertical K, forgetVertical L, fun _ => rfl⟩

def liftIso (e : Iso K L) : Equiv (horiz K) (horiz L) :=
  ⟨horizontal e.toMap, horizontal e.inv, fun z => e.left z, fun z => e.right z⟩

def liftSquare {P : Space.{w}} {Q : Space.{x}} {i : Map K L} {j : Map P Q}
    (e : Square i j) : Comparison (horizontal i) (horizontal j) :=
  ⟨liftIso e.source, liftIso e.target, fun z => e.comm z⟩

end Double
end RSTT.Simplicial.Transfer
