import TinyInterval

/-! Relative lifting with different witnesses at the two ends of a vertical
simplex. The underlying ordinary name is fixed. -/

namespace TinyInterval.Boundary

open Cell Labels Classifier

/-- The zero subobject of the powered interval. -/
def test : Test (power interval) where
  holds _ x := ∀ v, x.val v = false
  restrict {_ _} f {_} h := fun v => h ((lift f).cube v)

/-- A witness carries a lift of a horizontal line with initial value false. -/
def start : Map test.codes (labels Bool) where
  app _ _ _ _ := false
  natural _ _ := rfl

abbrev q := (source (labels Bool)).baseChange start
abbrev p := test.forget.comp q

def zero (X : Space) : Map X interval where
  app _ _ := ⟨fun _ => false, fun _ => id⟩
  natural _ _ := rfl

theorem zero_ok (X : Space) : (Test.transpose 1 test).Section (zero X) :=
  (Test.transpose_section 1 test _).mpr (fun _ _ _ => rfl)

/-- The simplicial boundary of Δ[1], constant in the cube direction. -/
abbrev boundary : Space.{0} where
  obj _ := Fin 2
  res _ := id
  res_id _ := rfl
  res_comp _ _ _ := rfl

abbrev simplex := represent ⟨0,1⟩

def ends : Map boundary simplex where
  app _ j := ⟨fun _ => (), fun _ => j, fun _ => trivial, fun _ => Nat.le_refl _⟩
  natural _ _ := rfl

theorem ends_mono : ends.Mono :=
  fun P _ _ h => congrArg (fun f : Hom P ⟨0,1⟩ => f.simplex 0) h

def values : Map (power boundary) (labels Bool) where
  app _ j _ _ := decide (j = 1)
  natural _ _ := rfl

def givenLifts : LiftOverPower 1 p ((zero simplex).comp ends) := by
  let b := test.classify (X := power boundary)
    ⟨powerMap ((zero simplex).comp ends), fun _ _ _ => rfl⟩
  exact ⟨Map.pair b (line (start.comp b) values) (source_line _ _), rfl⟩

def given := transposeLift 1 givenLifts

theorem extend_witness :
    ∃ b : LiftOverUnit 1 p (zero simplex), b.val.comp ends = given.val :=
  (Test.coverage 1 test (Map.Trivial.baseChange (source_trivial false) start)
    ends_mono (zero simplex) given).mpr (zero_ok simplex)

/-- Read the lifted endpoint at the constant simplex j by the inverse transpose. -/
def readEnd (b : LiftOverUnit 1 p (zero simplex)) (j : Fin 2) : Bool :=
  let y := (powerMap ends).app point j
  let a := (untransposeLift 1 b).val.app point y
  a.val.2 ((),true) 0

theorem endpoints (b : LiftOverUnit 1 p (zero simplex)) (e : b.val.comp ends = given.val)
    (j : Fin 2) : readEnd b j = decide (j = 1) := by
  have r : (unmateN 1 b.val).comp (powerMapN 1 ends) = givenLifts.val := by
    have k := mateN_natural_left 1 ends (unmateN 1 b.val)
    rw [mateN_unmateN, e] at k
    have v := congrArg (unmateN 1) k
    rw [unmateN_mateN] at v
    exact v.trans (congrArg Subtype.val (lift_back 1 givenLifts))
  have v := congrArg (fun f => Map.app f point j) r
  exact congrArg (fun a => a.val.2 ((),true) 0) v

theorem different :
    ∃ b : LiftOverUnit 1 p (zero simplex),
      b.val.comp ends = given.val ∧ readEnd b 0 ≠ readEnd b 1 := by
  obtain ⟨b,e⟩ := extend_witness
  refine ⟨b,e,?_⟩
  rw [endpoints b e, endpoints b e]
  decide

abbrev one : Space.{0} where
  obj _ := Unit
  res _ := id
  res_id _ := rfl
  res_comp _ _ _ := rfl

def atEnd (j : Fin 2) : Map one boundary where
  app _ _ := j
  natural _ _ := rfl

def choiceAt (j : Fin 2) : LiftOverUnit 1 p (zero one) :=
  transposeLift 1 (p := p) (A := zero one)
    ⟨givenLifts.val.comp (powerMap (atEnd j)), rfl⟩

theorem distinct : choiceAt 0 ≠ choiceAt 1 := by
  intro h
  have e := congrArg (fun a => (untransposeLift 1 (p := p) (A := zero one) a).val) h
  simp only [choiceAt, untransposeLift, transposeLift, unmateN_mateN] at e
  have v := congrArg (fun f => Map.app f point ()) e
  exact Bool.false_ne_true (congrArg (fun a => a.val.2 ((),true) 0) v)

/-- A single prescribed witness over zero cannot extend along the identity
code of the horizontal interval. The test fails at the opposite endpoint. -/
theorem obstruction :
    ¬ ∃ b : LiftOverUnit 1 p (Map.ident interval), b.val.comp (zero one) = (choiceAt 0).val := by
  intro h
  have hi : (zero one).Mono := fun _ _ _ _ => rfl
  have t := (Test.coverage 1 test (Map.Trivial.baseChange (source_trivial false) start)
    hi (Map.ident interval) (choiceAt 0)).mp h
  have e := (Test.transpose_section 1 test _).mp t point (axis point) ((),true)
  exact Bool.false_ne_true e.symm

end TinyInterval.Boundary
