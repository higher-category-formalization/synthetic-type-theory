import TinyInterval.Classifier.Spaces

/-! Finite tiny transposition with prescribed witnesses on a subobject. -/

universe s t u v w

namespace TinyInterval

namespace Map

/-- A monomorphism of presheaves, tested at every cube and simplex. -/
def Mono {K : Space.{s}} {X : Space.{t}} (i : Map K X) : Prop :=
  ∀ P (a b : K.obj P), i.app P a = i.app P b → a = b

/-- Right lifting against all monomorphisms of the indicated parameter sizes.
The square commutes strictly. There is no uniqueness requirement on fillers. -/
def Trivial {E : Space.{w}} {B : Space.{v}} (q : Map E B) : Prop :=
  ∀ {K : Space.{s}} {X : Space.{t}} (i : Map K X), i.Mono →
    ∀ (a : Map K E) (b : Map X B), q.comp a = b.comp i →
      ∃ c : Map X E, c.comp i = a ∧ q.comp c = b

theorem Mono.powerN {K : Space.{s}} {X : Space.{t}} {i : Map K X} (hi : i.Mono)
    (n : Nat) : (powerMapN n i).Mono := by
  induction n with
  | zero => exact hi
  | succ n ih => exact power_injective _ ih

end Map

variable {K : Space.{s}} {X : Space.{t}} {U : Space.{u}} {B : Space.{v}} {E : Space.{w}}

/-- Transposition preserves an entire lifting problem, including its upper face. -/
theorem mateN_square (n : Nat) (q : Map E B) (b : Map (powerN n X) B)
    (a : Map X (rightN n E)) :
    q.comp (unmateN n a) = b ↔ (rightMapN n q).comp a = mateN n b := by
  rw [← mateN_unmateN n a, unmateN_mateN, ← mateN_natural_right]
  constructor
  · intro h
    rw [h]
  · intro h
    have e := congrArg (unmateN n) h
    rwa [unmateN_mateN, unmateN_mateN] at e

/-- The right adjoint of any finite interval power preserves trivial displays. -/
theorem Map.Trivial.rightN {q : Map E B} (hq : Map.Trivial.{s,t} q) (n : Nat) :
    Map.Trivial.{s,t} (rightMapN n q) := by
  intro K X i hi a b e
  have sq : q.comp (unmateN n a) = (unmateN n b).comp (powerMapN n i) := by
    rw [mateN_square, mateN_natural_left, mateN_unmateN]
    exact e
  obtain ⟨c,r,h⟩ := hq _ (hi.powerN n) _ _ sq
  refine ⟨mateN n c, ?_, ?_⟩
  · rw [← mateN_natural_left, r, mateN_unmateN]
  · rw [← mateN_natural_right, h, mateN_unmateN]

/-- Right adjoints of strict tests still have at most one name above each
map, even when the witnesses carried over that name are not unique. -/
theorem Test.right_cancel (n : Nat) (φ : Test U) {f g : Map X (rightN n φ.codes)}
    (h : (rightMapN n φ.forget).comp f = (rightMapN n φ.forget).comp g) :
    f = g := by
  have hf : φ.forget.comp (unmateN n f) = φ.forget.comp (unmateN n g) := by
    rw [mateN_square, mateN_natural_right, mateN_unmateN]
    exact h
  have e := congrArg (mateN n) (φ.unique hf)
  rwa [mateN_unmateN, mateN_unmateN] at e

theorem rightMapN_comp (n : Nat) (f : Map E B) (g : Map B U) :
    rightMapN n (g.comp f) = (rightMapN n g).comp (rightMapN n f) := by
  induction n generalizing E B U with
  | zero => rfl
  | succ n ih => exact ih (rightMap f) (rightMap g)

/-- Fix the ordinary name A. Over the subobject i a witness has already
been supplied. It extends over A precisely when the transposed test holds.
The test has unique names, and q supplies the separate extension of proofs. -/
theorem Test.coverage (n : Nat) (φ : Test (powerN n U)) {q : Map E φ.codes}
    (hq : Map.Trivial.{s,t} q) {i : Map K X} (hi : i.Mono) (A : Map X U)
    (a : LiftOverUnit n (φ.forget.comp q) (A.comp i)) :
    (∃ b : LiftOverUnit n (φ.forget.comp q) A, b.val.comp i = a.val) ↔
      (transpose n φ).Section A := by
  rw [transpose_as_lift]
  constructor
  · rintro ⟨b, _⟩
    refine ⟨⟨(rightMapN n q).comp b.val, ?_⟩⟩
    exact (congrArg (fun f => Map.comp f b.val)
      (rightMapN_comp n q φ.forget).symm).trans b.property
  · rintro ⟨b⟩
    have eq : (rightMapN n q).comp a.val = b.val.comp i := by
      apply φ.right_cancel n
      exact (congrArg (fun f => Map.comp f a.val)
        (rightMapN_comp n q φ.forget).symm).trans
        (a.property.trans (congrArg (fun k => Map.comp k i) b.property.symm))
    obtain ⟨c,h,r⟩ := hq.rightN n i hi _ _ eq
    refine ⟨⟨c, ?_⟩, h⟩
    rw [rightMapN_comp]
    exact (congrArg (rightMapN n φ.forget).comp r).trans b.property

namespace Map

variable {E : Space.{w}} {B : Space.{v}} {Y : Space.{u}}

/-- Reindex a display at an arbitrary parameter. -/
def over (q : Map E B) (f : Map Y B) : Space.{max u w} where
  obj P := {p : Y.obj P × E.obj P // q.app P p.2 = f.app P p.1}
  res a p := ⟨(Y.res a p.val.1, E.res a p.val.2), by
    rw [q.natural, p.property, f.natural]⟩
  res_id _ := Subtype.ext (Prod.ext (Y.res_id _) (E.res_id _))
  res_comp _ _ _ := Subtype.ext (Prod.ext (Y.res_comp _ _ _) (E.res_comp _ _ _))

def baseChange (q : Map E B) (f : Map Y B) : Map (over q f) Y where
  app _ x := x.val.1
  natural _ _ := rfl

def above (q : Map E B) (f : Map Y B) : Map (over q f) E where
  app _ x := x.val.2
  natural _ _ := rfl

def pair {q : Map E B} {f : Map Y B} {X : Space.{t}} (b : Map X Y) (a : Map X E)
    (h : q.comp a = f.comp b) : Map X (over q f) where
  app P x := ⟨(b.app P x,a.app P x), congrArg (fun g => Map.app g P x) h⟩
  natural i x := Subtype.ext (Prod.ext (b.natural i x) (a.natural i x))

theorem Trivial.baseChange {q : Map E B} (hq : Map.Trivial.{s,t} q) (f : Map Y B) :
    Map.Trivial.{s,t} (q.baseChange f) := by
  intro K X i hi a b e
  have comm : q.comp ((q.above f).comp a) = (f.comp b).comp i := by
    apply Eq.trans _ (congrArg f.comp e)
    exact Map.ext fun P x => (a.app P x).property
  obtain ⟨c,h,r⟩ := hq i hi _ _ comm
  refine ⟨pair b c r, ?_, rfl⟩
  apply Map.ext
  intro P x
  exact Subtype.ext (Prod.ext (congrArg (fun g => Map.app g P x) e.symm)
    (congrArg (fun g => Map.app g P x) h))

end Map

end TinyInterval
