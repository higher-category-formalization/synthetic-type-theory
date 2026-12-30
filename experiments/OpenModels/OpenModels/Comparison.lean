import OpenModels.Atoms
import OpenCopy.Graph.Extensionality

/-!
# Comparing classes of observations with the input sets

Only realized representatives enter a comparison. A comparison can
supply or consume data, and can be specialized at an arbitrary input.
-/
namespace RSTT.OpenSemantics.Graph
open OpenOrdinary Interpretation
open Relative (push)
universe u v w
variable {S : Signature} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m : Nat} {ρ : M.Env n} {γ : Store M G m}

noncomputable section
open Classical

structure Comparison {R : Relation M G} (p : PER R) (K : Type w) where
  realize : K → Obs M G
  valid : ∀ x, R (realize x) (realize x)
  faithful : ∀ x y, R (realize x) (realize y) → x = y
  covers : ∀ a, R a a → ∃ x, R a (realize x)

namespace Comparison
variable {R : Relation M G} {p : PER R} {K : Type w} (q : Comparison p K)

def into (x : K) : p.Carrier := p.element (q.valid x)

def out (v : p.Carrier) : K := choose (q.covers _ (rep v).property)

theorem represents (v : p.Carrier) : R (rep v).val (q.realize (q.out v)) :=
  choose_spec (q.covers _ (rep v).property)

theorem into_out (v : p.Carrier) : q.into (q.out v) = v :=
  Eq.trans (Quotient.sound (p.symm (q.represents v))) (rep_eq v)

theorem out_into (x : K) : q.out (q.into x) = x :=
  q.faithful _ _ (p.equal.mp (q.into_out (q.into x)))

def inverse : Inverse q.into := ⟨q.out, q.out_into, q.into_out⟩

/-- A discrete presentation, including the empty one. -/
def discrete (p : PER R) (code : K → Obs M G)
    (inj : ∀ {x y}, code x = code y → x = y)
    (eq : ∀ a b, R a b ↔ ∃ x, a = code x ∧ b = code x) : Comparison p K where
  realize := code
  valid x := (eq _ _).mpr ⟨x, rfl, rfl⟩
  faithful x y r := by
    obtain ⟨z,e,h⟩ := (eq _ _).mp r
    exact inj (e.trans h.symm)
  covers a r := by
    obtain ⟨x,e,_⟩ := (eq _ _).mp r
    exact ⟨x, (eq _ _).mpr ⟨x,e,rfl⟩⟩

end Comparison

namespace Display
variable (i : Nat)

def base (p : PER (baseRel (M := M) (G := G) i)) : Comparison p (G.X i) :=
  .discrete p (input i) input_inj (fun _ _ => Iff.rfl)

def fiber (x : G.X i) (p : PER (fiberRel (M := M) i (input (G := G) i x))) :
    Comparison p (G.Y i x) :=
  .discrete p (output i x) output_inj (fun _ _ => at_input)

def specialized {a : Tm S n m} (x : G.X i) (e : term ρ γ a = input i x)
    (p : PER (rel ρ γ (.depSym i a))) : Comparison p (G.Y i x) :=
  .discrete p (output i x) output_inj (by rw [field_eq e]; intro; intro; rfl)

/-- Every external section has a graph, including in the finite model.
No choice of a value in a fiber is required unless a typed graph has
already supplied one. -/
def product (p : PER (rel ρ γ (sections i))) : Comparison p ((x : G.X i) → G.Y i x) where
  realize := encode i
  valid := encode_typed i
  faithful s t r := by
    funext x
    obtain ⟨y,a,b⟩ := sections_rel.mp r x
    rw [encode_at] at a b
    exact output_inj (a.trans b.symm)
  covers f h := by
    let s := fun x => choose (sections_rel.mp h x)
    refine ⟨s, sections_rel.mpr ?_⟩
    intro x
    exact ⟨s x, (choose_spec (sections_rel.mp h x)).1, encode_at i s x⟩

theorem read_at (p : PER (rel ρ γ (sections i))) (f : p.Carrier) (x : G.X i) :
    app (rep f).val (input i x) = output i x ((product i p).out f x) := by
  obtain ⟨y,a,b⟩ := sections_rel.mp ((product i p).represents f) x
  change app (encode i ((product i p).out f)) (input i x) = _ at b
  rw [encode_at] at b
  exact a.trans b.symm

end Display

end
end RSTT.OpenSemantics.Graph
