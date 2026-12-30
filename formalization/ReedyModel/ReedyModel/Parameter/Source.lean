import ReedyModel.Parameter.Rules
import Foundation.RSTT.Simplicial.Segal.Characterization

/-!
# Expanding the derived rules into Foundation proof trees

The expansion retains the derivation field of each Witness. In particular
the comparison at theorem55 is equality of the full pair of witnesses.
-/
namespace RSTT.Simplicial.Split.Parameter.Passage.Source
open Ordinary Segal
variable {n m l : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m} {A : Ty sig n m}

/-- Keep the chosen structural derivation of reindexing. This distinguishes
the weakening used at a generic horn from general simultaneous substitution. -/
inductive Rebase (B : Base theory.bare n) (Γ : Ctx sig n m) :
    {l : Nat} → Ctx sig n l → TSub sig n m l → Type where
  | wk {D} (d : IsType B Γ D) : Rebase B Γ (Γ.snoc D) TSub.shift
  | sub {l : Nat} {Δ : Ctx sig n l} {σ : TSub sig n m l} (s : TypedSubst B Γ Δ σ) :
      Rebase B Γ Δ σ

def Rebase.act {Δ : Ctx sig n l} {σ : TSub sig n m l}
    (r : Rebase B Γ Δ σ) (v : Witness B Γ A) : Witness B Δ (A.sub σ) :=
  match r with
  | .wk h => v.wk h
  | .sub s => v.subst s

def Rebase.form {Δ : Ctx sig n l} {σ : TSub sig n m l}
    (r : Rebase B Γ Δ σ) (t : IsType B Γ A) : IsType B Δ (A.sub σ) :=
  match r with
  | .wk h => t.wk h
  | .sub s => t.replace s

def Fills (B : Base theory.bare n) (Γ : Ctx sig n m) (A : Ty sig n m) :=
  ∀ {l} {Δ : Ctx sig n l} {σ : TSub sig n m l} {k}, Rebase B Γ Δ σ →
    HasType B Δ k (.diagram horn₂₁ (A.sub σ)) → Contr B Δ (filling (A.sub σ) k)

def source (B : Base theory.bare n) (Γ : Ctx sig n m) (A : Ty sig n m) : Test → Type
  | .segal => Witness B Γ (isSegal A)
  | .fillers => Fills B Γ A
  | .restriction => Witness B Γ (restrictionEquiv A)

def spineRule (c : Witness B Γ (isSegal A)) : Fills B Γ A := by
  intro l Δ σ k s d
  have w := s.act c
  rw [isSegal_sub] at w
  exact fromSegalAt d w

def projectionRule (t : IsType B Γ A) (c : Fills B Γ A) : Witness B Γ (restrictionEquiv A) := by
  let H := Diagram.form horn₂₁ t
  have d := H.newest
  rw [Ty.diagram_sub] at d
  have m := c (.wk H) d
  apply (stages t).projection.equivalence
  simp only [filling, Ty.mixed] at m
  exact m

def strictRule (t : IsType B Γ A) (e : Witness B Γ (restrictionEquiv A)) : Fills B Γ A := by
  intro l Δ σ k s d
  have w := s.act e
  rw [restrictionEquiv_sub] at w
  exact strictFilling (s.form t) w d

def composeRule (t : IsType B Γ A) (c : Fills B Γ A) : Witness B Γ (isSegal A) := by
  apply introduce t
  intro l Δ σ x y z f g s u v
  let a := c (.sub s) (canonical u v)
  exact (fillerIso u v).contractRight (a.convertContr (compareCanonical u v))

def expand (t : IsType B Γ A) {i j} : Passage i j → source B Γ A i → source B Γ A j
  | .id _ => fun x => x
  | .spine => spineRule
  | .projection => projectionRule t
  | .strict => strictRule t
  | .compose => composeRule t
  | .seq f g => fun x => expand t g (expand t f x)

def proofs (t : IsType B Γ A) (p : Passage .segal .restriction)
    (q : Passage .restriction .segal) :
    Witness B Γ ((isSegal A).arrow (restrictionEquiv A)) ×
    Witness B Γ ((restrictionEquiv A).arrow (isSegal A)) := by
  constructor
  · let h := segalForm t
    have a := h.newest
    rw [isSegal_sub] at a
    refine Witness.lam ?_
    rw [restrictionEquiv_sub]
    exact expand (t.wk h) p a.witness
  · let h := restrictionForm t
    have a := h.newest
    rw [restrictionEquiv_sub] at a
    refine Witness.lam ?_
    rw [isSegal_sub]
    exact expand (t.wk h) q a.witness

set_option maxHeartbeats 600000 in
theorem expansion (t : IsType B Γ A) : proofs t forward backward = theorem55 t := rfl

end RSTT.Simplicial.Split.Parameter.Passage.Source

/-!
# Certificates for proof transfer at the derived rules of 5.5

A certificate must expand to the specified pair of source witnesses,
including their typing derivations. Target interpretation factors through
the certificate. Different choices give paths in the two function types.
It does not require a total interpreter for the extended syntax.
-/
namespace RSTT.Simplicial.Split.Parameter.Passage.Source
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open Ordinary Segal
noncomputable section
universe u
variable {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m} {A : Ty sig n m}
  {E : Double.{u}}

abbrev Pair (B : Base theory.bare n) (Γ : Ctx sig n m) (A : Ty sig n m) :=
    Witness B Γ ((isSegal A).arrow (restrictionEquiv A)) ×
    Witness B Γ ((restrictionEquiv A).arrow (isSegal A))

structure Certificate (t : IsType B Γ A) (w : Pair B Γ A) where
  right : Passage .segal .restriction
  left : Passage .restriction .segal
  expands : proofs t right left = w

def certificate (t : IsType B Γ A) : Certificate t (theorem55 t) :=
  ⟨forward,backward,expansion t⟩

namespace Certificate
variable {t : IsType B Γ A} {w : Pair B Γ A}
  (d : Certificate t w) (h : IsReedyFibrant (obj E))

def toRestriction :
    (arrow (Pasting.isSegal h) (Pasting.restrictionTest h)).Value :=
  (model h).denote d.right

def fromRestriction :
    (arrow (Pasting.restrictionTest h) (Pasting.isSegal h)).Value :=
  (model h).denote d.left

theorem uniqueRight (d' : Certificate t w) :
    Nonempty (TypeOver.identity (arrow (Pasting.isSegal h) (Pasting.restrictionTest h))
      (d.toRestriction h) (d'.toRestriction h)).Value :=
  coherent h d.right d'.right

theorem uniqueLeft (d' : Certificate t w) :
    Nonempty (TypeOver.identity (arrow (Pasting.restrictionTest h) (Pasting.isSegal h))
      (d.fromRestriction h) (d'.fromRestriction h)).Value :=
  coherent h d.left d'.left

include d in
theorem viaProof : Nonempty (Pasting.isSegal h).Value ↔ IsSegalSpace (obj E) :=
  transfer h d.right d.left

end Certificate
end
end RSTT.Simplicial.Split.Parameter.Passage.Source
