import OpenCopy.Graph.Soundness

/-!
# An arbitrary external display as a parameter

There is a countable signature of independent pairs Xᵢ, Yᵢ(x).
The parameters at a given interpretation can be empty. The ground
element required by the unit syntax belongs to neither parameter.
-/
namespace RSTT.OpenSemantics.Graph
open OpenOrdinary Interpretation
open Relative (push)
universe u v w
variable {S : Signature} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m : Nat} {ρ : M.Env n} {γ : Store M G m}

noncomputable section

/-- Assign one external display to every pair of symbols. No inhabitant
of X or of any Y x is required. The map G.X i can vary with i in general. -/
def assign (X : Type v) (Y : X → Type v) (finiteOnly : Bool := false) : Ground.{v} :=
  { carrier := PUnit
    star := .unit
    finiteOnly := finiteOnly
    X := fun _ => X
    Y := fun _ => Y }

/-- If base and fibers are supplied at different levels, raise them
independently to the maximum. -/
def assignLift (X : Type v) (Y : X → Type w) : Ground.{max v w} :=
  assign (ULift.{w} X) (fun x => ULift.{v} (Y x.down))

namespace Display

def input (i : Nat) (x : G.X i) : Obs M G := singletonVal (.baseTag i x)

def output (i : Nat) (x : G.X i) (y : G.Y i x) : Obs M G := singletonVal (.fiberTag i x y)

theorem input_inj {i : Nat} {x y : G.X i} (h : input (M := M) i x = input i y) : x = y := by
  have e : Token.baseTag (M := M) i x = .baseTag i y :=
    (congrFun h (.baseTag i x)).mp rfl
  cases e
  rfl

theorem output_inj {i : Nat} {x : G.X i} {y z : G.Y i x}
    (h : output (M := M) i x y = output i x z) : y = z := by
  have e : Token.fiberTag (M := M) i x y = .fiberTag i x z :=
    (congrFun h (.fiberTag i x y)).mp rfl
  cases e
  rfl

/-- Substituting an external input into the parameter gives exactly the
corresponding fiber relation. -/
theorem at_input {i : Nat} {x : G.X i} {a b : Obs M G} :
    fiberRel i (input i x) a b ↔ ∃ y, a = output i x y ∧ b = output i x y := by
  constructor
  · rintro ⟨⟨⟨u,y⟩,e⟩,h,k⟩
    have d : x = u := input_inj e
    subst u
    exact ⟨y,h,k⟩
  · rintro ⟨y,h,k⟩
    exact ⟨⟨⟨x,y⟩,rfl⟩,h,k⟩

theorem field_eq {i : Nat} {a : Tm S n m} {x : G.X i}
    (e : term ρ γ a = input i x) :
    rel ρ γ (.depSym i a) = named (.fiberTag i x) := by
  rw [rel, e]
  funext u v
  exact propext at_input

/-- Ordinary functions over an open indexed family. -/
def sections (i : Nat) : Ty S n m := .pi (.domain i) (.depSym i (.var 0))

def formed {T : Theory S} {B : Base T n} {Γ : Ctx S n m} (w : WFContext B Γ) (i : Nat) :
    IsType B Γ (sections i) :=
  let x := Derivation.domainF i w
  .piF x (.fiberF (.var (.snoc w x) 0))

theorem sections_rel {i : Nat} {f g : Obs M G} :
    rel ρ γ (sections i) f g ↔
      ∀ x, ∃ y, app f (input i x) = output i x y ∧ app g (input i x) = output i x y := by
  constructor
  · intro e x
    exact at_input.mp (e _ _ ⟨x,rfl,rfl⟩)
  · rintro e _ _ ⟨x,rfl,rfl⟩
    exact at_input.mpr (e x)

/-- A one-token test per input works for both choices of demand. -/
def encode (i : Nat) (s : ∀ x, G.Y i x) : Obs M G :=
  fun t => ∃ x, t = .arrow (.one (.baseTag i x)) (.fiberTag i x (s x))

theorem encode_at (i : Nat) (s : ∀ x, G.Y i x) (x : G.X i) :
    app (encode (M := M) i s) (input i x) = output i x (s x) := by
  funext t
  apply propext
  constructor
  · rintro ⟨d,⟨z,e⟩,h⟩
    cases e
    have q : Token.baseTag (M := M) i z = .baseTag i x := h PUnit.unit
    cases q
    rfl
  · intro h
    exact ⟨.one (.baseTag i x), ⟨x, congrArg _ h⟩, fun _ => rfl⟩

theorem encode_typed (i : Nat) (s : ∀ x, G.Y i x) :
    rel ρ γ (sections i) (encode i s) (encode i s) :=
  sections_rel.mpr fun x => ⟨s x, encode_at i s x, encode_at i s x⟩

end Display
end
end RSTT.OpenSemantics.Graph
