import Foundation.RSTT.Simplicial.Segal.Horn
import Foundation.RSTT.Ordinary.Derived.Extension.Restriction

/-!
# RS 5.5. The Segal condition as a single restriction equivalence

Both implications are terms. The argument uses judgmental inverses and
path induction. The contractibility proofs never require 4.6.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n}

def stages (t : IsType B Γ A) :
    CompositeExtension B Γ (.empty (power 2)) horn₂₁ triangle (A.ps .weaken) .abort :=
  let d := (Diagram.form triangle t).openExt
  ⟨.ofEmpty _, horn₂₁InSimplex, d.ctx, d.family, d.boundary⟩

def restrictionEquiv (A : Ty sig n m) : Ty sig n m :=
  (Ty.diagram triangle A).isEquiv (.diagram horn₂₁ A) (.restriction horn₂₁)

theorem restrictionEquiv_sub (A : Ty sig n m) (σ : TSub sig n m l) :
    (restrictionEquiv A).sub σ = restrictionEquiv (A.sub σ) := by
  rw [restrictionEquiv, Ty.isEquiv_sub, Ty.diagram_sub, Ty.diagram_sub, Tm.restriction_sub]
  rfl

def restrictionForm (t : IsType B Γ A) : IsType B Γ (restrictionEquiv A) :=
  (stages t).projection.map.isEquiv (Diagram.form horn₂₁ t)

/-- At an arbitrary horn, the type with prescribed boundary maps by
an equivalence to the ordinary homotopy fiber of restriction. -/
def fillingEquiv (t : IsType B Γ A) (d : HasType B Γ k (.diagram horn₂₁ A)) :
    Witness B Γ ((filling A k).isEquiv
      ((Ty.diagram triangle A).fiber (.diagram horn₂₁ A) (.restriction horn₂₁) k)
      (Projection.inclusion (.joinExtensionMap triangle) k)) := by
  have q := (stages t).projection.strictEquiv d
  rw [Ty.extensionFiber_inst] at q
  exact q

def strictFilling (t : IsType B Γ A) (e : Witness B Γ (restrictionEquiv A))
    (d : HasType B Γ k (.diagram horn₂₁ A)) : Contr B Γ (filling A k) := by
  have q := (stages t).projection.contractAt e d
  rw [Ty.extensionFiber_inst] at q
  exact q

def fromRestriction (t : IsType B Γ A) (e : Witness B Γ (restrictionEquiv A)) :
    Witness B Γ (isSegal A) := by
  apply introduce t
  intro l Δ σ x y z f g s u v
  have w := e.subst s
  rw [restrictionEquiv_sub] at w
  let c := strictFilling (t.replace s) w (canonical u v)
  exact (fillerIso u v).contractRight (c.convertContr (compareCanonical u v))

def fromSegalAt (d : HasType B Γ k (.diagram horn₂₁ A)) (c : Witness B Γ (isSegal A)) :
    Contr B Γ (filling A k) :=
  let u := Side.bottom.read d
  let v := Side.right.read d
  let j := fillerIso u v
  let r := JudgmentalRetract.mk j.forward j.backward j.left
  (r.contract (specialize c u v)).convertContr (.tySym (compareHorn d))

def toRestriction (t : IsType B Γ A) (c : Witness B Γ (isSegal A)) :
    Witness B Γ (restrictionEquiv A) := by
  let H := Diagram.form horn₂₁ t
  have d := H.newest
  rw [Ty.diagram_sub] at d
  have w := c.wk H
  rw [isSegal_sub] at w
  have m := fromSegalAt d w
  apply (stages t).projection.equivalence
  simp only [filling, Ty.mixed] at m
  exact m

/-- The two arrows inhabit object-language function types under Γ. -/
def theorem55 (t : IsType B Γ A) :
    Witness B Γ ((isSegal A).arrow (restrictionEquiv A)) ×
    Witness B Γ ((restrictionEquiv A).arrow (isSegal A)) := by
  constructor
  · let h := segalForm t
    have a := h.newest
    rw [isSegal_sub] at a
    refine Witness.lam ?_
    rw [restrictionEquiv_sub]
    exact toRestriction (t.wk h) a.witness
  · let h := restrictionForm t
    have a := h.newest
    rw [restrictionEquiv_sub] at a
    refine Witness.lam ?_
    rw [isSegal_sub]
    exact fromRestriction (t.wk h) a.witness

end RSTT.Simplicial.Segal
