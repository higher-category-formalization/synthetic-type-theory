import Simplicial.Lifts

/-!
# Ordinary nerves

Use a single arrow type with source and target. The value of `seq` on
a noncomposable pair is immaterial. All laws and all uses of composition
below require matching endpoints. This avoids transporting along
equalities of vertices when restricting along a simplex operator.
-/
namespace RSTT.Simplicial.Transfer

universe u v

structure Cat where
  Obj : Type u
  Mor : Type v
  src : Mor → Obj
  tgt : Mor → Obj
  id : Obj → Mor
  seq : Mor → Mor → Mor
  src_id : ∀ x, src (id x) = x
  tgt_id : ∀ x, tgt (id x) = x
  left : ∀ f, seq (id (src f)) f = f
  right : ∀ f, seq f (id (tgt f)) = f
  first : ∀ f g, tgt f = src g → src (seq f g) = src f
  last : ∀ f g, tgt f = src g → tgt (seq f g) = tgt g
  assoc : ∀ f g h, tgt f = src g → tgt g = src h → seq (seq f g) h = seq f (seq g h)

namespace Cat

variable (C : Cat.{u,v}) {m n : Nat}

/-- Objects and composites of a functor [n] → C. -/
structure String (n : Nat) where
  obj : Fin (n+1) → C.Obj
  mor : ∀ i j : Fin (n+1), i ≤ j → C.Mor
  src : ∀ i j h, C.src (mor i j h) = obj i
  tgt : ∀ i j h, C.tgt (mor i j h) = obj j
  id : ∀ i, mor i i (Fin.le_refl _) = C.id (obj i)
  seq : ∀ i j k h e, C.seq (mor i j h) (mor j k e) = mor i k (Fin.le_trans h e)

variable {C}

@[ext] theorem String.ext {a b : C.String n} (o : ∀ i, a.obj i = b.obj i)
    (e : ∀ i j h, a.mor i j h = b.mor i j h) : a = b := by
  have i := funext o
  have j : a.mor = b.mor := by funext x y p; exact e x y p
  cases a; cases b; cases i; cases j; rfl

def String.pull (x : C.String n) (f : Arrow m n) : C.String m where
  obj i := x.obj (f i)
  mor i j h := x.mor (f i) (f j) (f.mono h)
  src _ _ _ := x.src _ _ _
  tgt _ _ _ := x.tgt _ _ _
  id _ := x.id _
  seq _ _ _ _ _ := x.seq _ _ _ _ _

def nerve (C : Cat.{u,v}) : Space where
  level n := C.String n
  pull f x := x.pull f
  id _ := rfl
  comp _ _ _ := rfl

/-- A vertex of [m] × [2]. -/
structure Node (m : Nat) where
  i : Fin (m+1)
  j : Fin 3

namespace Node

def Goes (x y : Node m) : Prop := x.i ≤ y.i ∧ x.j ≤ y.j

theorem refl (x : Node m) : x.Goes x := ⟨Fin.le_refl _, Fin.le_refl _⟩

theorem Goes.trans {x y z : Node m} (p : x.Goes y) (q : y.Goes z) : x.Goes z :=
  ⟨Fin.le_trans p.1 q.1, Fin.le_trans p.2 q.2⟩

/-- The edge fits in one of the two adjacent faces. -/
def Short (x y : Node m) : Prop := y.j.val ≤ x.j.val + 1

instance (x y : Node m) : Decidable (x.Short y) := inferInstanceAs (Decidable (_ ≤ _))

def mid (y : Node m) : Node m := ⟨y.i, ⟨1, by decide⟩⟩

theorem split {x y : Node m} (h : x.Goes y) (p : ¬ x.Short y) :
    x.Goes y.mid ∧ y.mid.Goes y := by
  unfold Short at p
  exact ⟨⟨h.1,show x.j.val ≤ 1 by omega⟩, Fin.le_refl _, show 1 ≤ y.j.val by omega⟩

theorem into (x y : Node m) : x.Short y.mid :=
  show 1 ≤ x.j.val + 1 by omega

theorem out (x y : Node m) : x.mid.Short y :=
  show y.j.val ≤ 1+1 by omega

end Node

/-- A horn parametrized by [m]. The data compose on either square strip. -/
structure Strips (C : Cat.{u,v}) (m : Nat) where
  obj : Node m → C.Obj
  edge : ∀ x y : Node m, x.Goes y → x.Short y → C.Mor
  src : ∀ x y h p, C.src (edge x y h p) = obj x
  tgt : ∀ x y h p, C.tgt (edge x y h p) = obj y
  id : ∀ x, edge x x x.refl (Nat.le_succ x.j.val) = C.id (obj x)
  seq : ∀ x y z h e p q r,
    C.seq (edge x y h p) (edge y z e q) = edge x z (h.trans e) r

namespace Strips
open Node

variable (s : Strips C m) {x y z u : Node m}

/-- Extend across a long edge via the middle vertex at the target index. -/
def full (x y : Node m) (h : x.Goes y) : C.Mor :=
  if p : x.Short y then s.edge x y h p else
    C.seq (s.edge x y.mid (split h p).1 (into x y)) (s.edge y.mid y (split h p).2 (out y y))

theorem direct (h : x.Goes y) (p : x.Short y) : s.full x y h = s.edge x y h p :=
  dite_eq_left p

theorem long (h : x.Goes y) (p : ¬ x.Short y) :
    s.full x y h = C.seq (s.edge x y.mid (split h p).1 (into x y))
      (s.edge y.mid y (split h p).2 (out y y)) := dite_eq_right p

theorem join {h : x.Goes y} {e : y.Goes z} {p : x.Short y} {q : y.Short z} :
    C.tgt (s.edge x y h p) = C.src (s.edge y z e q) := (s.tgt _ _ _ _).trans (s.src _ _ _ _).symm

theorem first (h : x.Goes y) : C.src (s.full x y h) = s.obj x := by
  by_cases p : x.Short y
  · rw [s.direct h p, s.src]
  · rw [s.long h p, C.first _ _ s.join, s.src]

theorem last (h : x.Goes y) : C.tgt (s.full x y h) = s.obj y := by
  by_cases p : x.Short y
  · rw [s.direct h p, s.tgt]
  · rw [s.long h p, C.last _ _ s.join, s.tgt]

theorem unit (x : Node m) : s.full x x x.refl = C.id (s.obj x) :=
  (s.direct x.refl (Nat.le_succ x.j.val)).trans (s.id x)

/-- Independence of the index at which one switches strips. -/
theorem across (h : x.Goes y) (e : y.Goes z) (p : x.Short y) (q : y.Short z)
    (r : ¬x.Short z) (k : y.Goes z.mid) :
    C.seq (s.edge x y h p) (s.edge y z e q) = s.full x z (h.trans e) := by
  let l := (split (h.trans e) r).2
  have b := s.seq y z.mid z k l (into y z) (out z z) q
  rw [← b, ← C.assoc _ _ _ s.join s.join, s.seq _ _ _ _ _ _ _ (into x z), s.long _ r]

theorem compose (h : x.Goes y) (e : y.Goes z) :
    C.seq (s.full x y h) (s.full y z e) = s.full x z (h.trans e) := by
  by_cases r : x.Short z
  · have p : x.Short y := Nat.le_trans e.2 r
    have q : y.Short z := Nat.le_trans r (Nat.succ_le_succ h.2)
    rw [s.direct h p, s.direct e q, s.direct _ r, s.seq _ _ _ _ _ _ _ r]
  by_cases p : x.Short y
  · rw [s.direct h p]
    by_cases q : y.Short z
    · rw [s.direct e q]
      exact s.across h e p q r ⟨e.1, show y.j.val ≤ 1 by unfold Short at p r; omega⟩
    · rw [s.long e q, ← C.assoc _ _ _ s.join s.join,
        s.seq _ _ _ _ _ _ _ (into x z), s.long _ r]
  · have q : y.Short z := by unfold Short at p ⊢; omega
    let a := (split h p).1
    let b := (split h p).2
    rw [s.long h p, s.direct e q, C.assoc _ _ _ s.join s.join,
      s.seq _ _ _ _ _ _ _ (out y z)]
    exact s.across a (b.trans e) (into x y) (out y z) r ⟨e.1, Fin.le_refl _⟩

end Strips
end Cat
end RSTT.Simplicial.Transfer
