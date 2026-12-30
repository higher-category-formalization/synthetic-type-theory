import Weighted.Adjunction

/-!
# Pasting along a union in bisimplicial sets

An explicit cover by two subobjects computes their pushout along
the intersection. Every choice of a side gives the same result.
This lets both sides of the interchange argument use a single domain.
-/
namespace RSTT.Simplicial.Transfer.Weighted
open Double
universe u v w t s q

variable {I : Double.{u}} {L : Double.{v}} {R : Double.{w}} {U : Double.{t}}
  {T : Double.{s}} {X : Double.{q}} {m n : Nat}

structure Cover (i : Hom I L) (j : Hom I R) (l : Hom L U) (r : Hom R U) where
  agree : l.comp i = r.comp j
  left : ∀ {m n} (a b : L.level m n), l.app a = l.app b → a = b
  right : ∀ {m n} (a b : R.level m n), r.app a = r.app b → a = b
  meet : ∀ {m n} (a : L.level m n) (b : R.level m n), l.app a = r.app b →
    ∃ z : I.level m n, i.app z = a ∧ j.app z = b
  split : ∀ {m n} (z : U.level m n),
    {a : L.level m n // l.app a = z} ⊕ {b : R.level m n // r.app b = z}

def Fills (p : Hom U T) (X : Double.{q}) : Prop :=
  ∀ f : Hom U X, ∃ g : Hom T X, g.comp p = f

namespace Cover

variable {i : Hom I L} {j : Hom I R} {l : Hom L U} {r : Hom R U}
  (c : Cover i j l r) {f : Hom L X} {g : Hom R X} (e : f.comp i = g.comp j)

def value (f : Hom L X) (g : Hom R X) (z : U.level m n) : X.level m n :=
  match c.split z with
  | .inl a => f.app a.val
  | .inr b => g.app b.val

include c e in
theorem compatible (a : L.level m n) (b : R.level m n) (h : l.app a = r.app b) :
    f.app a = g.app b := by
  obtain ⟨x, rfl, rfl⟩ := c.meet a b h
  exact Hom.at e x

include e in
theorem value_left (a : L.level m n) : c.value f g (l.app a) = f.app a := by
  unfold value
  cases c.split (l.app a) with
  | inl b => exact congrArg f.app (c.left b.val a b.property)
  | inr b => exact (c.compatible e a b.val b.property.symm).symm

include e in
theorem value_right (b : R.level m n) : c.value f g (r.app b) = g.app b := by
  unfold value
  cases c.split (r.app b) with
  | inl a => exact c.compatible e a.val b a.property
  | inr a => exact congrArg g.app (c.right a.val b a.property)

def glue (e : f.comp i = g.comp j) : Hom U X where
  app := c.value f g
  nat := by
    intro k l' m n a b z
    cases c.split z with
    | inl y =>
      rw [← y.property, ← l.nat, c.value_left e, c.value_left e, f.nat]
    | inr y =>
      rw [← y.property, ← r.nat, c.value_right e, c.value_right e, g.nat]

include c in
theorem unique {h k : Hom U X} (a : h.comp l = k.comp l) (b : h.comp r = k.comp r) :
    h = k := by
  apply Hom.ext
  intro m n z
  cases c.split z with
  | inl x => rw [← x.property]; exact Hom.at a x.val
  | inr x => rw [← x.property]; exact Hom.at b x.val

include c in
theorem universal (e : f.comp i = g.comp j) :
    ∃ d : Hom U X, d.comp l = f ∧ d.comp r = g ∧
      ∀ d' : Hom U X, d'.comp l = f → d'.comp r = g → d' = d :=
  let a : (c.glue e).comp l = f := Hom.ext (c.value_left e)
  let b : (c.glue e).comp r = g := Hom.ext (c.value_right e)
  ⟨c.glue e, a, b, fun _ s t => c.unique (s.trans a.symm) (t.trans b.symm)⟩

include c in
theorem fills (p : Hom U T) (X : Double.{q}) :
    Fills p X ↔ ∀ (f : Hom L X) (g : Hom R X), f.comp i = g.comp j →
      ∃ d : Hom T X, d.comp (p.comp l) = f ∧ d.comp (p.comp r) = g := by
  constructor
  · intro h f g e
    obtain ⟨d,a,b,_⟩ := c.universal e
    obtain ⟨t,s⟩ := h d
    exact ⟨t, (congrArg (fun y => Hom.comp y l) s).trans a,
      (congrArg (fun y => Hom.comp y r) s).trans b⟩
  · intro h f
    obtain ⟨d,a,b⟩ := h (f.comp l) (f.comp r) (congrArg f.comp c.agree)
    exact ⟨d, c.unique a b⟩

end Cover
end RSTT.Simplicial.Transfer.Weighted
