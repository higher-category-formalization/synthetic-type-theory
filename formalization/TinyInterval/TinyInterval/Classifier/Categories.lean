import TinyInterval.Classifier.Selection

/-! Horn tests and the conditional category classifier. -/

universe u v w t

namespace TinyInterval

open Cell

namespace Cell

/-- Retraction onto j ≤ i. Functions or elements on the triangle are
represented by data on the square fixed by this map. -/
def cut (P : Cell) : Hom P.next.next P.next.next where
  cube x := (x.1, x.1.2 && x.2)
  simplex := id
  cube_mono h := by
    refine ⟨h.1, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true]
    intro e
    exact ⟨h.1.2 e.1, h.2 e.2⟩
  simplex_mono h := h

def bottom (P : Cell) : Hom P.next P.next.next := endpoint P.next false
def far (P : Cell) : Hom P.next P.next.next := lift (endpoint P true)
def diagonal (P : Cell) : Hom P.next P.next.next := graph (axis P)

theorem cut_idempotent (P : Cell) : cut P ≫ cut P = cut P := by
  apply Hom.ext
  · intro x
    change (x.1, x.1.2 && (x.1.2 && x.2)) = (x.1, x.1.2 && x.2)
    simp
  · intro i
    rfl

theorem cut_bottom (P : Cell) : bottom P ≫ cut P = bottom P := by
  apply Hom.ext
  · intro x
    change (x, x.2 && false) = (x, false)
    simp
  · intro i
    rfl

theorem cut_far (P : Cell) : far P ≫ cut P = far P := rfl

theorem cut_diagonal (P : Cell) : diagonal P ≫ cut P = diagonal P := by
  apply Hom.ext
  · intro x
    change (x, x.2 && x.2) = (x, x.2)
    simp
  · intro i
    rfl

end Cell

namespace Classifier

variable {X : Space.{u}} {U : Space.{v}} {E : Space.{w}} {T : Space.{t}}

/-- Fill a horn over the triangular part of a square σ. The leg determines
whether the second specified edge is 12 or 02. -/
def Filler (p : Map E U) {P : Cell} (σ : U.obj P.next.next)
    (leg : Hom P.next P.next.next) (l b : E.obj P.next) (h : E.obj P.next.next) : Prop :=
  E.res (cut P) h = h ∧ p.app _ h = U.res (cut P) σ ∧
    E.res (bottom P) h = l ∧ E.res leg h = b

/-- Relative inner horn Λ²₁ with two composable edges. -/
def InnerAt (p : Map E U) (P : Cell) (σ : U.obj P.next.next) : Prop :=
  ∀ l b, p.app _ l = U.res (bottom P) σ → p.app _ b = U.res (far P) σ →
    E.res (endpoint P true) l = E.res (endpoint P false) b →
    Unique (Filler p (P := P) σ (far P) l b)

def Inner (p : Map E U) (A : Map X U) : Prop :=
  ∀ P (σ : X.obj P.next.next), InnerAt p P (A.app _ σ)

/-- Local Λ²₀ test over the degeneracy of the given base edge. The second
edge has the same source and projects to the same base edge. -/
def LocalAt (p : Map E U) (P : Cell) (l : E.obj P.next) : Prop :=
  ∀ b, p.app _ b = p.app _ l → E.res (endpoint P false) b = E.res (endpoint P false) l →
    Unique (Filler p (P := P) (U.res (drop P.next) (p.app _ l)) (diagonal P) l b)

def locally (p : Map E U) : Test (power E) :=
  Test.stable (U := power E) (LocalAt p)

def LocalLiftsAt (p : Map E U) (P : Cell) (g : U.obj P.next) : Prop :=
  ∀ a, p.app P a = U.res (endpoint P false) g →
    Unique fun l => Lift p g a l ∧ (locally p).holds P l

/-- The parameter fiber records conditions on individual codes. In the
intended interpretation it tests simpliciality and Rezk completeness. -/
def catTest (p : Map E U) (fiber : Test U) : Test U :=
  fiber.meet ((Test.transpose 2 (Test.stable (U := power (power U)) (InnerAt p))).meet
    (Test.transpose 1 (Test.stable (U := power U) (LocalLiftsAt p))))

abbrev Cat (p : Map E U) (fiber : Test U) := (catTest p fiber).codes

theorem cat_section (p : Map E U) (fiber : Test U) (A : Map X U) :
    Test.Section (catTest p fiber) A ↔
      fiber.Section A ∧ Inner p A ∧ Selected p (locally p) A := by
  rw [catTest, Test.meet_section, Test.meet_section]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · exact (Test.transpose_section 2 _ A).trans (Test.stable_section _ _)
  · exact (Test.transpose_section 1 _ A).trans (Test.stable_section _ _)

/-- The n = 2 and n = 1 lifted displays bound together over one family. -/
theorem cat_lifts (p : Map E U) (fiber : Test U) (A : Map X U) :
    Test.Section (catTest p fiber) A ↔ fiber.Section A ∧
      Nonempty (LiftOverUnit 2 (Test.stable (U := power (power U)) (InnerAt p)).forget A) ∧
      Nonempty (LiftOverUnit 1 (Test.stable (U := power U) (LocalLiftsAt p)).forget A) := by
  rw [catTest, Test.meet_section, Test.meet_section]
  exact and_congr_right fun _ => and_congr (Test.transpose_as_lift 2 _ A)
    (Test.transpose_as_lift 1 _ A)

theorem factors_Cat (p : Map E U) (fiber : Test U) (A : Map X U) :
    (∃ F : Map X (Cat p fiber), (catTest p fiber).forget.comp F = A) ↔
      fiber.Section A ∧ Inner p A ∧ Selected p (locally p) A :=
  ((catTest p fiber).factor A).trans (cat_section p fiber A)

/-- Universal Λ²₀ test in the pullback to X. The rest of the base triangle
may vary independently of the given edge. -/
def Universal (p : Map E U) (A : Map X U) {P : Cell} (x : X.obj P.next)
    (l : E.obj P.next) : Prop :=
  ∀ Q (f : Hom Q P) (σ : X.obj Q.next.next), X.res (bottom Q) σ = X.res (lift f) x →
    ∀ b, p.app _ b = A.app _ (X.res (diagonal Q) σ) →
    E.res (endpoint Q false) b = E.res (endpoint Q false) (E.res (lift f) l) →
      Unique (Filler p (P := Q) (A.app _ σ) (diagonal Q) (E.res (lift f) l) b)

/-- A universal edge passes the local test, by choosing the triangle that
is constant in its second coordinate. -/
theorem Universal.local_test {p : Map E U} {A : Map X U} {P : Cell} {x : X.obj P.next}
    {l : E.obj P.next} (h : Universal p A (P := P) x l) (over : p.app _ l = A.app _ x) :
    (locally p).holds P l := by
  intro Q f b hb src
  have same : p.app _ (E.res (lift f) l) = A.app _ (X.res (lift f) x) := by
    rw [p.natural, over, A.natural]
  have bot : X.res (bottom Q) (X.res (drop Q.next) (X.res (lift f) x)) = X.res (lift f) x :=
    (X.res_comp _ _ _).trans (X.res_id _)
  have diag : X.res (diagonal Q) (X.res (drop Q.next) (X.res (lift f) x)) = X.res (lift f) x :=
    (X.res_comp _ _ _).trans (X.res_id _)
  have r := h Q f (X.res (drop Q.next) (X.res (lift f) x)) bot b
    ((hb.trans same).trans (congrArg (A.app _) diag.symm)) src
  rw [A.natural, ← same] at r
  exact r

/-- A strict cocartesian family combines the fiber, inner and unrestricted
outer horn tests. The existence of a lift is all that is requested here. -/
def Cocartesian (p : Map E U) (fiber : Test U) (A : Map X U) : Prop :=
  fiber.Section A ∧ Inner p A ∧
    ∀ P (x : X.obj P.next) a, p.app P a = U.res (endpoint P false) (A.app P.next x) →
      ∃ l, Lift p (A.app P.next x) a l ∧ Universal p A (P := P) x l

/-- Additional geometry for the chosen base X and decoding map p.
The first field is the strict local uniqueness input. The second is
the local-to-global step on a coherently selected system of lifts.
The appropriate simplicial and completeness assumptions must be checked
when furnishing this record. -/
structure Geometry (p : Map E U) (fiber : Test U) (X : Space.{u}) : Prop where
  local_unique : ∀ (A : Map X U), fiber.Section A → Inner p A →
    ∀ P (x : X.obj P.next) a l k,
      Lift p (A.app _ x) a l → (locally p).holds P l →
      Lift p (A.app _ x) a k → (locally p).holds P k → l = k
  promote : ∀ (A : Map X U), fiber.Section A → Inner p A → Selected p (locally p) A →
    ∀ P (x : X.obj P.next) l, p.app _ l = A.app _ x → (locally p).holds P l →
      Universal p A (P := P) x l

theorem cat_iff {p : Map E U} {fiber : Test U} (geom : Geometry p fiber X) (A : Map X U) :
    Test.Section (catTest p fiber) A ↔ Cocartesian p fiber A := by
  rw [cat_section]
  constructor
  · rintro ⟨hf, hi, sel⟩
    refine ⟨hf, hi, ?_⟩
    intro P x a e
    obtain ⟨l, ⟨hl, loc⟩, _⟩ := sel P x a e
    exact ⟨l, hl, geom.promote A hf hi sel P x l hl.1 loc⟩
  · rintro ⟨hf, hi, lifts⟩
    refine ⟨hf, hi, ?_⟩
    intro P x a e
    obtain ⟨l, hl, gl⟩ := lifts P x a e
    have loc := gl.local_test hl.1
    exact ⟨l, ⟨hl, loc⟩, fun k hk => geom.local_unique A hf hi P x a k l hk.1 hk.2 hl loc⟩

/-- A map equivalence over the type of code families. -/
structure Classification (φ : Test U) (pred : Map X U → Prop) where
  encode : {A : Map X U // pred A} → Map X φ.codes
  decode : Map X φ.codes → {A : Map X U // pred A}
  left : ∀ A, decode (encode A) = A
  right : ∀ F, encode (decode F) = F
  over : ∀ F, (decode F).val = φ.forget.comp F

def classify (φ : Test U) (pred : Map X U → Prop) (h : ∀ A, φ.Section A ↔ pred A) :
    Classification φ pred where
  encode A := φ.classify ⟨A.val, (h _).mpr A.property⟩
  decode F := ⟨φ.forget.comp F, (h _).mp (φ.decode F).property⟩
  left _ := rfl
  right _ := rfl
  over _ := rfl

def classifyS (p : Map E U) (X : Space.{u}) :
    Classification (acov p) (fun A : Map X U => Covariant p A) :=
  classify _ _ (acov_section p)

def classifyCat {p : Map E U} {fiber : Test U} (geom : Geometry p fiber X) :
    Classification (catTest p fiber) (fun A : Map X U => Cocartesian p fiber A) :=
  classify _ _ (cat_iff geom)

end Classifier

end TinyInterval
