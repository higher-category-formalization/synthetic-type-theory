import InternalUniverse.Fibrancy
import Diagrams.Split.Names

/-!
Small dependent products for the actual split display.
At a fixed generalized element of the base, a slot contains values over
all arrows of the two simplex categories and all slots over that element.
Naturality is propositional, even when the original base and total spaces
live in a larger universe than the argument and value slots.
-/
namespace RSTT.Simplicial.UniverseExtension.Small
open Transfer Transfer.Double Families Families.Universe Split
universe u v w
variable {E B Y D : Double.{u}} {p : Hom E B} {q : Hom Y E}

namespace Table
variable (S : Presentation.{v} p) (T : Presentation.{w} q) {m n : Nat} (b : B.level m n)

abbrev Values : Type (max v w) :=
  ∀ {k l} (i : Arrow k m) (j : Arrow l n) (x : S.Slot (B.pull i j b)),
    T.Slot (S.read (B.pull i j b) x)

def atPoint (t : Values S T b) {k l} (i : Arrow k m) (j : Arrow l n)
    (x : E.level k l) (h : p.app x = B.pull i j b) : Y.level k l :=
  T.read _ (t i j (S.write _ x h))

theorem over (t : Values S T b) {k l} (i : Arrow k m) (j : Arrow l n)
    (x : E.level k l) (h : p.app x = B.pull i j b) :
    q.app (atPoint S T b t i j x h) = x :=
  (T.over _ _).trans (S.read_write _ _ _)

def Natural (t : Values S T b) : Prop :=
  ∀ {k l r s} (i : Arrow k m) (j : Arrow l n) x h (f : Arrow r k) (g : Arrow s l),
    Y.pull f g (atPoint S T b t i j x h) =
      atPoint S T b t (i.comp f) (j.comp g) (E.pull f g x)
        (by rw [p.nat,h,B.comp])

abbrev Solution := {t : Values S T b // Natural S T b t}

def read (t : Solution S T b) : Cell p q m n :=
  ⟨b, atPoint S T b t.val, over S T b t.val,t.property⟩

theorem lookup (t : Solution S T b) {k l} (i : Arrow k m) (j : Arrow l n)
    (x : S.Slot (B.pull i j b)) :
    (read S T b t).val i j (S.read _ x) (S.over _ x) = T.read _ (t.val i j x) := by
  have h : S.write _ (S.read _ x) (S.over _ x) = x := S.inj _ (S.read_write _ _ _)
  exact congrArg (fun y => T.read _ (t.val i j y)) h

theorem inj {x y : Solution S T b} (h : read S T b x = read S T b y) : x = y := by
  apply Subtype.ext
  funext k l i j z
  have same {c d : Cell p q m n} (e : c = d) (r : E.level k l) (hc hd) :
      c.val i j r hc = d.val i j r hd := by cases e; rfl
  exact T.inj _ ((lookup S T b x i j z).symm.trans
    ((same h (S.read _ z) (S.over _ z) (S.over _ z)).trans (lookup S T b y i j z)))

variable (c : Cell p q m n) (e : c.atBase = b)

def values : Values S T b :=
  fun i j x => T.write _ (c.val i j (S.read _ x) (by rw [e]; exact S.over _ x))
    (c.over _ _ _ _)

theorem values_at {k l} (i : Arrow k m) (j : Arrow l n) x h :
    atPoint S T b (values S T b c e) i j x h =
      c.val i j x (by rw [e]; exact h) := by
  unfold atPoint values
  rw [T.read_write]
  exact (show ∀ y hy, y = x → c.val i j y hy =
    c.val i j x (by rw [e]; exact h) by
      intro y hy eq; cases eq; rfl) _ _ (S.read_write _ _ _)

def write : Solution S T b :=
  ⟨values S T b c e,fun i j x h f g =>
    (congrArg (Y.pull f g) (values_at S T b c e i j x h)).trans
      ((c.nat i j x _ f g).trans (values_at S T b c e _ _ _ _).symm)⟩

theorem read_write : read S T b (write S T b c e) = c :=
  Cell.ext e.symm fun i j x h _ => values_at S T b c e i j x h

end Table

def product (S : Presentation.{v} p) (T : Presentation.{w} q) :
    Presentation.{max v w} (dependent p q) where
  Slot := Table.Solution S T
  read := Table.read S T
  over _ _ := rfl
  write := Table.write S T
  read_write := Table.read_write S T
  inj := by intro m n b x y h; exact Table.inj S T b h

variable {f : Hom Y D}

def pi (S : Presentation.{v} p) (T : Presentation.{w} f) :
    Presentation.{max v w} (function p f) :=
  product ((pullback p (proj p D)).present S) ((pullback f (ev p D)).present T)

def sigma (S : Presentation.{v} p) (T : Presentation.{w} f) :
    Presentation.{max v w} (sum p f) :=
  ((pullback f (ev p D)).present T).compose ((pullback p (proj p D)).present S)

end RSTT.Simplicial.UniverseExtension.Small
