import Semantics.Fibers
import Foundation.RSTT.Ordinary.Derived.Identity.Relative

/-!
# A semantic inhabitant of the actual type used for Axiom 4.6

In the discrete tree fragment an ordinary function must have one common
output. For 4.6 the target fiber is independent of the input contraction,
so it suffices to select one contraction whenever one exists. Choosing
from the target predicate alone makes reindexing compatible with this
selection, even when the source has no elements.
-/

namespace RSTT.Semantics.Relative.Contraction
open Ordinary Interpretation
noncomputable section
open Classical

universe u v
variable {S : Signature} {T : Theory S} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m l k : Nat} {B : Base T n} {Γ : Ctx S n m} {A : Ty S n m}
  {ρ : M.Env n} {γ : Store M G m} {I : Cube S} {φ ψ : Shape I}
  {X : Ty S (n+1) m} {a : Tm S (n+1) m}

/-- Reading and writing contractions uses the actual nested Σ and Π
in Ty.isContr. Discrete paths force the entire fiber to be a singleton. -/
def read (c : Fiber ρ γ A.isContr) : Typed.Contr (Fiber ρ γ A) where
  center := ⟨c.val.left, c.property.2.1⟩
  paths y := by
    have h : member ρ (push γ c.val.left) (A.sub TSub.shift) y.val := by
      rw [member_sub]
      exact y.property
    have p := c.property.2.2.2 _ h
    exact Typed.Path.intro (Subtype.ext p.2.1)

def write (c : Typed.Contr (Fiber ρ γ A)) : Fiber ρ γ A.isContr := by
  refine ⟨.pair c.center.val (.constant (.refl c.center.val)), rfl,
    c.center.property, rfl, fun y h => ?_⟩
  rw [member_sub] at h
  have e : c.center.val = y := congrArg Subtype.val (c.paths ⟨y,h⟩).eq
  refine ⟨?_, e, rfl⟩
  rw [member_sub, member_sub]
  exact c.center.property

private def chooseValue (P : Value M G → Prop) : Value M G :=
  if h : ∃ v, P v then Classical.choose h else .ground G.star

private theorem chosen {P : Value M G → Prop} (c : Subtype P) : P (chooseValue P) := by
  have h : ∃ v, P v := ⟨c.val,c.property⟩
  rw [chooseValue, dite_eq_left h]
  exact Classical.choose_spec h

def witness (ρ : M.Env n) (γ : Store M G m) (A : Ty S n m) : Value M G :=
  .constant (chooseValue (member ρ γ A.isContr))

theorem realizes (w : Formed ρ γ (.ext φ ψ X a)) :
    member ρ γ (.relativeFunext φ ψ X a) (witness ρ γ (.ext φ ψ X a)) := by
  refine ⟨rfl, fun c hc => ?_⟩
  rw [member_sub]
  exact chosen (write (Boundary.relative46 w
    (fun x => read ⟨c.atPoint x.val, hc.2.1 _ x.property⟩)))

def instance46 (ok : M.Models T) (d : IsType B Γ (.ext φ ψ X a)) (hd : WithJ d)
    (w : Valid B Γ ρ γ) : Fiber ρ γ (.relativeFunext φ ψ X a) :=
  ⟨witness ρ γ (.ext φ ψ X a), realizes (soundJ ok d hd w)⟩

theorem witness_sub (ρ : M.Env n) (γ : Store M G l) (σ : TSub S n m l) (A : Ty S n m) :
    witness ρ γ (A.sub σ) = witness ρ (pullTerms ρ γ σ) A := by
  unfold witness
  rw [← Ty.isContr_sub, funext (member_sub ρ γ σ A.isContr)]

theorem witness_ps (ρ : M.Env k) (γ : Store M G m) (σ : PSub S n k) (A : Ty S n m) :
    witness ρ γ (A.ps σ) = witness (M.pull ρ σ) γ A := by
  have e : A.isContr.ps σ = (A.ps σ).isContr := by
    simp only [Ty.isContr, Ty.cone, Ty.fromPoint, Ty.ps, Ty.mixed, Tm.mixed, Tm.ps]
    rfl
  unfold witness
  rw [← e, funext (member_ps ρ σ γ A.isContr)]

end
end RSTT.Semantics.Relative.Contraction
