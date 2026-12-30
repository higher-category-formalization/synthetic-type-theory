import TinyInterval.Adjunction

/-! Transposing sections over a finite power of the interval. -/

universe u v w

namespace TinyInterval

open Cell

variable {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}}

/-- Iterate the construction for tests over a finite dimension. -/
def powerN : Nat → Space.{u} → Space.{u}
  | 0, X => X
  | n + 1, X => power (powerN n X)

def powerMapN : (n : Nat) → Map X Y → Map (powerN n X) (powerN n Y)
  | 0, f => f
  | n + 1, f => powerMap (powerMapN n f)

def rightN : Nat → Space.{u} → Space.{u}
  | 0, X => X
  | n + 1, X => rightN n (right X)

def mateN {Y : Space.{v}} : (n : Nat) → Map (powerN n X) Y → Map X (rightN n Y)
  | 0, f => f
  | n + 1, f => mateN n (mate f)

def unmateN {Y : Space.{v}} : (n : Nat) → Map X (rightN n Y) → Map (powerN n X) Y
  | 0, g => g
  | n + 1, g => unmate (unmateN n g)

theorem unmateN_mateN (n : Nat) (f : Map (powerN n X) Y) :
    unmateN n (mateN n f) = f := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    change unmate (unmateN n (mateN n (mate f))) = f
    rw [ih]
    exact unmate_mate f

theorem mateN_unmateN (n : Nat) (g : Map X (rightN n Y)) :
    mateN n (unmateN n g) = g := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    change mateN n (mate (unmate (unmateN n g))) = g
    rw [mate_unmate]
    exact ih g

theorem mateN_natural_left (n : Nat) (h : Map X Y) (f : Map (powerN n Y) Z) :
    mateN n (f.comp (powerMapN n h)) = (mateN n f).comp h := by
  induction n generalizing Z with
  | zero => rfl
  | succ n ih =>
    change mateN n (mate (f.comp (powerMap (powerMapN n h)))) = _
    exact (congrArg (mateN n) (mate_natural_left (powerMapN n h) f)).trans (ih (mate f))

/-- A test is a strict subpresheaf, presented by a stable proposition at
each generalized element. -/
structure Test (U : Space.{u}) where
  holds : ∀ P, U.obj P → Prop
  restrict : ∀ {P Q} (f : Hom P Q) {x : U.obj Q}, holds Q x → holds P (U.res f x)

namespace Test

/-- A section of the pullback along A, in the strict subobject semantics. -/
def Section (φ : Test Y) (A : Map X Y) : Prop :=
  ∀ P (x : X.obj P), φ.holds P (A.app P x)

theorem pull {φ : Test Z} {f : Map Y Z} (h : Section φ f) (g : Map X Y) :
    Section φ (f.comp g) := fun P x => h P (g.app P x)

theorem powerMapN_comp (n : Nat) (f : Map X Y) (g : Map Y Z) :
    powerMapN n (g.comp f) = (powerMapN n g).comp (powerMapN n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [powerMapN, ih]
    rfl

/-- For every generalized element of the classifier, test all restrictions
along extended cells. This is the external strict version of LICS 2026,
Lemma 10. -/
def transpose (n : Nat) (φ : Test (powerN n Y)) : Test Y where
  holds _ x := Section φ (powerMapN n (element x))
  restrict {_ _} f {_} h := by
    rw [element_natural, powerMapN_comp]
    exact pull h _

theorem of_elements (n : Nat) (φ : Test (powerN n Y)) (A : Map X Y) :
    Section φ (powerMapN n A) ↔
      ∀ P (x : X.obj P), Section φ ((powerMapN n A).comp (powerMapN n (element x))) := by
  constructor
  · intro h P x
    exact pull h _
  · intro h P x
    have cover : ∀ (m : Nat) (R : Cell) (z : (powerN m X).obj R),
        ∃ (Q : Cell) (y : X.obj Q) (a : (powerN m (represent Q)).obj R),
          (powerMapN m (element y)).app R a = z := by
      intro m
      induction m with
      | zero => exact fun R z => ⟨R, z, ident R, X.res_id z⟩
      | succ m ih => exact fun R z => ih R.next z
    obtain ⟨Q, y, a, e⟩ := cover n P x
    rw [← e]
    exact h Q y P a

/-- Substitution in both the cube and simplex directions is built into
the section test. The classifying presheaf Y and the base X are arbitrary. -/
theorem transpose_section (n : Nat) (φ : Test (powerN n Y)) (A : Map X Y) :
    Section (transpose n φ) A ↔ Section φ (powerMapN n A) := by
  rw [of_elements n φ A]
  unfold Section transpose
  simp only [element_post, powerMapN_comp]
  rfl

end Test

def rightMapN {X : Space.{u}} {Y : Space.{v}} :
    (n : Nat) → Map X Y → Map (rightN n X) (rightN n Y)
  | 0, f => f
  | n + 1, f => rightMapN n (rightMap f)

theorem mateN_natural_right (n : Nat) (f : Map (powerN n X) Y) (g : Map Y Z) :
    mateN n (g.comp f) = (rightMapN n g).comp (mateN n f) := by
  induction n generalizing Y Z with
  | zero => rfl
  | succ n ih => exact ih (mate f) (rightMap g)

/-- A section of a display p above the powered map. -/
abbrev LiftOverPower (n : Nat) (p : Map Z (powerN n Y)) (A : Map X Y) :=
  {s : Map (powerN n X) Z // p.comp s = powerMapN n A}

/-- A lift to the pullback of the right adjoint of p along the unit,
presented as a commuting triangle over the unchanged base. -/
abbrev LiftOverUnit (n : Nat) (p : Map Z (powerN n Y)) (A : Map X Y) :=
  {s : Map X (rightN n Z) //
    (rightMapN n p).comp s = (mateN n (Map.ident (powerN n Y))).comp A}

theorem transpose_triangle (n : Nat) (p : Map Z (powerN n Y)) (A : Map X Y)
    (s : Map (powerN n X) Z) :
    (rightMapN n p).comp (mateN n s) = (mateN n (Map.ident (powerN n Y))).comp A ↔
      p.comp s = powerMapN n A := by
  rw [← mateN_natural_left, ← mateN_natural_right]
  constructor
  · intro e
    have t := congrArg (unmateN n) e
    rw [unmateN_mateN, unmateN_mateN] at t
    exact t
  · intro e
    rw [e]
    rfl

def transposeLift (n : Nat) {p : Map Z (powerN n Y)} {A : Map X Y} (s : LiftOverPower n p A) :
    LiftOverUnit n p A := ⟨mateN n s.val, (transpose_triangle _ _ _ _).mpr s.property⟩

def untransposeLift (n : Nat) {p : Map Z (powerN n Y)} {A : Map X Y} (s : LiftOverUnit n p A) :
    LiftOverPower n p A := by
  refine ⟨unmateN n s.val, (transpose_triangle _ _ _ _).mp ?_⟩
  rw [mateN_unmateN]
  exact s.property

theorem lift_back (n : Nat) {p : Map Z (powerN n Y)} {A : Map X Y} (s : LiftOverPower n p A) :
    untransposeLift n (transposeLift n s) = s := Subtype.ext (unmateN_mateN n s.val)

theorem lift_forward (n : Nat) {p : Map Z (powerN n Y)} {A : Map X Y} (s : LiftOverUnit n p A) :
    transposeLift n (untransposeLift n s) = s := Subtype.ext (mateN_unmateN n s.val)

/-- Contravariance of transposed strict tests along any parameter map. -/
def Test.pullback (φ : Test Y) (k : Map X Y) : Test X where
  holds P x := φ.holds P (k.app P x)
  restrict {_ _} a {_} h := by
    rw [k.natural]
    exact φ.restrict a h

theorem Test.transpose_pullback (n : Nat) (φ : Test (powerN n Y)) (k : Map X Y)
    (P : Cell) (x : X.obj P) :
    ((Test.transpose n φ).pullback k).holds P x ↔
      (Test.transpose n (φ.pullback (powerMapN n k))).holds P x := by
  change Test.Section φ (powerMapN n (element (k.app P x))) ↔ _
  rw [element_post, Test.powerMapN_comp]
  rfl

end TinyInterval
