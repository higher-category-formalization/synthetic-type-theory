import Foundation.RSTT.Simplicial.Segal.ShapeProducts

/-!
# RS 5.6 with explicit internal premises

Abstract over pointwise Segal evidence and the one extensionality
instance indexed by the horn. An interpretation can then supply a
semantic realizer for the latter directly. No choice of a syntactic
proof of extensionality is required.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

section
variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {X : Ty sig n m} {Y : Ty sig n (m+1)}

def piAssumption (X : Ty sig n m) (Y : Ty sig n (m+1)) : Ty sig n m :=
  .pi (.diagram horn₂₁ (.pi X Y)) (piPremise X Y)

theorem piPremise_sub (X : Ty sig n m) (Y : Ty sig n (m+1)) (σ : TSub sig n m l) :
    (piPremise X Y).sub σ.lift = piPremise (X.sub σ) (Y.sub σ.lift) := by
  simp only [piPremise, Ty.weakFunext, Ty.arrow_sub, Ty.sub, Ty.isContr_sub,
    ← Ty.mixed, Ty.sub_comp, TSub.lift_comp, TSub.shift_lift]
  rfl

theorem piAssumption_sub (X : Ty sig n m) (Y : Ty sig n (m+1)) (σ : TSub sig n m l) :
    (piAssumption X Y).sub σ = piAssumption (X.sub σ) (Y.sub σ.lift) := by
  rw [piAssumption, Ty.sub, Ty.diagram_sub, Ty.sub, piPremise_sub]
  rfl

def piAssumptionForm (y : IsType B (Γ.snoc X) Y) : IsType B Γ (piAssumption X Y) :=
  .piF (Diagram.form horn₂₁ (.piF y.regular.ctx.openCtx.2 y)) (piPremiseForm y)

def withPiAssumption (y : IsType B (Γ.snoc X) Y) (s : Witness B (Γ.snoc X) (isSegal Y)) :
    Witness B Γ ((piAssumption X Y).arrow (isSegal (.pi X Y))) := by
  let p := piAssumptionForm y
  let a := y.regular.ctx.openCtx.2.wk p
  let d := (TypedSubst.shift p.extend).lift a.extend (.tyRefl a)
  have q := s.subst d
  rw [isSegal_sub] at q
  have h := p.newest
  rw [piAssumption_sub] at h
  refine Witness.lam ?_
  rw [isSegal_sub, Ty.sub]
  exact segalPi (y.replace d) q h.expand.witness

def rule56Pi (y : IsType B (Γ.snoc X) Y) :
    Witness B Γ ((Ty.pi X (isSegal Y)).arrow
      ((piAssumption X Y).arrow (isSegal (.pi X Y)))) := by
  let t := y.regular.ctx.openCtx.2
  let p := Derivation.piF t (segalForm y)
  have s := p.newest
  rw [Ty.sub, isSegal_sub] at s
  let r := s.expand
  refine Witness.lam ?_
  rw [Ty.arrow_sub, piAssumption_sub, isSegal_sub, Ty.sub]
  exact withPiAssumption r.regular.out.openPi.1 r.witness

end

section
variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {I : Cube sig} {K : Shape I} {Y : Ty sig (n+1) m}

def shapeAssumption (K : Shape I) (Y : Ty sig (n+1) m) : Ty sig n m :=
  .pi (.diagram horn₂₁ (.shapePi K Y)) (shapePremise K Y)

theorem shapeAssumption_shift (K : Shape I) (Y : Ty sig (n+1) m) :
    (shapeAssumption K Y).sub TSub.shift = shapeAssumption K (Y.sub TSub.shift) := by
  rw [shapeAssumption, Ty.sub, Ty.diagram_sub, shapePremise, Ty.relativeFunext_sub]
  simp only [shapeAssumption, shapePremise, ShapeExchange.face, Ty.shapePi, Ty.sub]
  rw [← Ty.mixed, TSub.ps_lift, Ty.shift_sub]
  rfl

def shapeAssumptionForm (w : WFContext B Γ) (y : IsType (B.over K) (Γ.ps .weaken) Y) :
    IsType B Γ (shapeAssumption K Y) :=
  .piF (Diagram.form horn₂₁ (emptyData w y).form) (shapePremiseData w y).relativeFunext

def withShapeAssumption (w : WFContext B Γ) (y : IsType (B.over K) (Γ.ps .weaken) Y)
    (s : Witness (B.over K) (Γ.ps .weaken) (isSegal Y)) :
    Witness B Γ ((shapeAssumption K Y).arrow (isSegal (.shapePi K Y))) := by
  let p := shapeAssumptionForm w y
  let d := p.extend.rebase (.enter w.wf K)
  have q := s.typed.weaken d
  simp only [Judgment.sub, isSegal_sub] at q
  have h := p.newest
  rw [shapeAssumption_shift] at h
  refine Witness.lam ?_
  rw [isSegal_sub]
  exact segalShapeAt p.extend (y.weaken d) q.witness h.expand.witness

def rule56Shape (w : WFContext B Γ) (y : IsType (B.over K) (Γ.ps .weaken) Y) :
    Witness B Γ ((Ty.shapePi K (isSegal Y)).arrow
      ((shapeAssumption K Y).arrow (isSegal (.shapePi K Y)))) := by
  let p := (emptyData w (segalForm y)).form
  have s := p.newest
  rw [Ty.sub, isSegal_sub] at s
  let r := s.openSection
  refine Witness.lam ?_
  rw [Ty.arrow_sub, shapeAssumption_shift, isSegal_sub]
  exact withShapeAssumption p.extend r.regular.out.openPi.1 r.witness

end
end RSTT.Simplicial.Segal
