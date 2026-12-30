import TinyInterval.Transpose

/-! Classifying strict families by a subpresheaf of codes. -/

universe u v w t

namespace TinyInterval

open Cell

namespace Test

variable {X : Space.{u}} {U : Space.{v}} {T : Space.{w}}

/-- Force a condition at every stage of restriction. -/
def stable (pred : ∀ P, U.obj P → Prop) : Test U where
  holds P x := ∀ Q (a : Hom Q P), pred Q (U.res a x)
  restrict {_ _} a {_} h Q b := by rw [U.res_comp]; exact h Q (b ≫ a)

theorem stable_section (pred : ∀ P, U.obj P → Prop) (A : Map X U) :
    Section (stable pred) A ↔ ∀ P x, pred P (A.app P x) := by
  constructor
  · intro h P x
    have e := h P x P (ident P)
    rw [U.res_id] at e
    exact e
  · intro h P x Q a
    rw [← A.natural]
    exact h Q _

def meet (φ ψ : Test U) : Test U where
  holds P x := φ.holds P x ∧ ψ.holds P x
  restrict {_ _} f {_} h := ⟨φ.restrict f h.1, ψ.restrict f h.2⟩

theorem meet_section (φ ψ : Test U) (A : Map X U) :
    Section (meet φ ψ) A ↔ Section φ A ∧ Section ψ A :=
  ⟨fun h => ⟨fun P x => (h P x).1, fun P x => (h P x).2⟩,
    fun h P x => ⟨h.1 P x, h.2 P x⟩⟩

/-- The classifier is a subpresheaf in the same value universe as U. -/
abbrev codes (φ : Test U) : Space.{v} where
  obj P := { x : U.obj P // φ.holds P x }
  res f x := ⟨U.res f x.val, φ.restrict f x.property⟩
  res_id x := Subtype.ext (U.res_id x.val)
  res_comp f g x := Subtype.ext (U.res_comp f g x.val)

def forget (φ : Test U) : Map φ.codes U where
  app _ x := x.val
  natural _ _ := rfl

/-- Decode a classified family to a map into U. -/
def decode (φ : Test U) (F : Map X φ.codes) :
    { A : Map X U // Section φ A } :=
  ⟨φ.forget.comp F, fun P x => (F.app P x).property⟩

def classify (φ : Test U) (A : { A : Map X U // Section φ A }) :
    Map X φ.codes where
  app P x := ⟨A.val.app P x, A.property P x⟩
  natural f x := Subtype.ext (A.val.natural f x)

theorem classify_decode (φ : Test U) (F : Map X φ.codes) :
    φ.classify (φ.decode F) = F := rfl

theorem decode_classify (φ : Test U) (A : { A : Map X U // Section φ A }) :
    φ.decode (φ.classify A) = A := rfl

theorem classify_natural (φ : Test U) (A : Map X U) (h : Section φ A) (f : Map T X) :
    φ.classify ⟨A.comp f, pull h f⟩ = (φ.classify ⟨A, h⟩).comp f := rfl

theorem factor (φ : Test U) (A : Map X U) :
    (∃ F : Map X φ.codes, φ.forget.comp F = A) ↔ Section φ A := by
  constructor
  · rintro ⟨F, rfl⟩
    exact (φ.decode F).property
  · intro h
    exact ⟨φ.classify ⟨A, h⟩, rfl⟩

theorem unique (φ : Test U) {F G : Map X φ.codes}
    (h : φ.forget.comp F = φ.forget.comp G) : F = G := by
  apply Map.ext
  intro P x
  exact Subtype.ext (congrArg (fun f => Map.app f P x) h)

/-- Eliminate a test represented by the pullback along the unit. -/
theorem lift_criterion (n : Nat) (φ : Test (powerN n U)) (A : Map X U) :
    Nonempty (LiftOverUnit n φ.forget A) ↔ Section φ (powerMapN n A) := by
  rw [← factor]
  constructor
  · rintro ⟨s⟩
    exact ⟨(untransposeLift n s).val, (untransposeLift n s).property⟩
  · rintro ⟨s, hs⟩
    exact ⟨transposeLift n (p := φ.forget) (A := A) ⟨s, hs⟩⟩

/-- Compare the pointwise test with the pullback of the actual right
adjoint of its display. The value of A is fixed in both descriptions. -/
theorem transpose_as_lift (n : Nat) (φ : Test (powerN n U)) (A : Map X U) :
    Section (transpose n φ) A ↔ Nonempty (LiftOverUnit n φ.forget A) :=
  (transpose_section n φ A).trans (lift_criterion n φ A).symm

end Test

/-- Strict unique existence in a set of cells. -/
def Unique {α : Type u} (p : α → Prop) : Prop :=
  ∃ a, p a ∧ ∀ b, p b → b = a

theorem Unique.eq {α : Type u} {p : α → Prop} {a b : α}
    (h : Unique p) (ha : p a) (hb : p b) : a = b := by
  obtain ⟨_, _, u⟩ := h
  exact (u _ ha).trans (u _ hb).symm

namespace Cell

def endpoint (P : Cell) (b : Bool) : Hom P P.next :=
  graph ⟨fun _ => b, fun _ => id⟩

theorem endpoint_natural {P Q : Cell} (a : Hom P Q) (b : Bool) :
    endpoint P b ≫ lift a = a ≫ endpoint Q b := rfl

end Cell

namespace Classifier

variable {X : Space.{u}} {U : Space.{v}} {E : Space.{w}} {T : Space.{t}}

/-- The map p decodes codes in U. A base arrow and an element above its
source are the input to the covariant lifting property. -/
def Lift (p : Map E U) {P : Cell} (g : U.obj P.next) (a : E.obj P) (l : E.obj P.next) :
    Prop := p.app _ l = g ∧ E.res (endpoint P false) l = a

def CovEdge (p : Map E U) (P : Cell) (g : U.obj P.next) : Prop :=
  ∀ a, p.app P a = U.res (endpoint P false) g → Unique (Lift p g a)

/-- The covariance test applies to the decoded family after pullback by A.
X and U need no Segal or completeness assumptions for this strict criterion. -/
def Covariant (p : Map E U) (A : Map X U) : Prop :=
  ∀ P (x : X.obj P.next), CovEdge p P (A.app P.next x)

def acov (p : Map E U) : Test U :=
  Test.transpose 1 (Test.stable (U := power U) (CovEdge p))

abbrev S (p : Map E U) : Space.{v} := (acov p).codes

theorem acov_section (p : Map E U) (A : Map X U) :
    Test.Section (acov p) A ↔ Covariant p A :=
  (Test.transpose_section 1 _ A).trans (Test.stable_section _ _)

/-- Strict analogue of GWB, Lemma 6.2. The underlying map is unchanged. -/
theorem factors_S (p : Map E U) (A : Map X U) :
    (∃ F : Map X (S p), (acov p).forget.comp F = A) ↔ Covariant p A :=
  ((acov p).factor A).trans (acov_section p A)

theorem acov_lift (p : Map E U) (A : Map X U) :
    Test.Section (acov p) A ↔
      Nonempty (LiftOverUnit 1 (Test.stable (U := power U) (CovEdge p)).forget A) :=
  Test.transpose_as_lift 1 _ A

theorem generic_S (p : Map E U) : Covariant p (acov p).forget :=
  (factors_S _ _).mp ⟨Map.ident _, rfl⟩

end Classifier

end TinyInterval
