import ReedyModel.Evaluation.Generated
/-!
# Converting a partial reading

Preservation transfers an existing reading along a syntactic term
equality. It does not supply an initial reading for either term.
Induction on type equalities gives both directions of conversion
for type names, also under the dependent and point binders.
-/
namespace RSTT.Simplicial.Split.Geometry
open Ordinary Descent Transfer Transfer.Double Families
noncomputable section
universe u

def Preserves (R : Evaluation.{u}) : Prop :=
  ∀ {n m} {B : Base theory.bare n} {Γ : Ctx sig n m} {X : Double.{u}} {e : Assignment B m X}
    {x y A T s}, Legal R Γ e → TmEq B Γ x y A → Named R e A T → R e x T s → R e y T s

structure Consistent (R : Evaluation.{u}) : Prop extends Closed R where
  unique : Functional R
  preserve : Preserves R

namespace Consistent
variable {R : Evaluation.{u}} (h : Consistent R)
  {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
  {X : Double.{u}} {e : Assignment B m X} {A C : Ty sig n m}

include h

theorem laws : Laws R := ⟨h.toWeakening,h.sub,h.unique⟩

theorem convert {n m} {B : Base theory.bare n} {Γ : Ctx sig n m} {A C : Ty sig n m}
    (d : TyEq B Γ A C) {X : Double.{u}} {e : Assignment B m X} {T}
    (w : Legal R Γ e) : Named R e A T ↔ Named R e C T :=
  match n, m, B, Γ, A, C, d with
  | _, _, _, _, _, _, .symbolEq a .. => by simp [Theory.bare] at a
  | _, _, _, _, _, _, .tyRefl _ => Iff.rfl
  | _, _, _, _, _, _, .tySym p => (convert p w).symm
  | _, _, _, _, _, _, .tyTrans p q => (convert p w).trans (convert q w)
  | _, _, _, _, _, _, .pathEq p a b => by
    constructor
    · intro z
      cases z with
      | path v x y => exact .path ((convert p w).mp v) (h.preserve w a v x) (h.preserve w b v y)
    · intro z
      cases z with
      | path v x y =>
        have t := (convert p w).mpr v
        exact .path t (h.preserve w (.sym a) t x) (h.preserve w (.sym b) t y)
  | _, _, _, _, _, _, .piEq k p q => by
    constructor
    · intro z
      cases z with
      | pi a b =>
        exact .pi ((convert p w).mp a)
          ((convert q (h.laws.snoc k.regular.ctx.wf w a)).mp b)
    · intro z
      cases z with
      | pi a b =>
        have v := (convert p w).mpr a
        exact .pi v ((convert q (h.laws.snoc k.regular.ctx.wf w v)).mpr b)
  | _, _, _, _, _, _, .sigmaEq k p q => by
    constructor
    · intro z
      cases z with
      | sigma a b =>
        exact .sigma ((convert p w).mp a)
          ((convert q (h.laws.snoc k.regular.ctx.wf w a)).mp b)
    · intro z
      cases z with
      | sigma a b =>
        have v := (convert p w).mpr a
        exact .sigma v ((convert q (h.laws.snoc k.regular.ctx.wf w v)).mpr b)
  | _, _, _, _, _, _, .extEq i u p a => by
    constructor
    · intro z
      cases z with
      | ext j t r =>
        exact .ext j ((convert p (h.laws.over u.wf w _)).mp t)
          (h.preserve (h.laws.over u.wf w _) a (h.laws.boundary u.wf j t) r)
    · intro z
      cases z with
      | ext j t r =>
        have s := (convert p (h.laws.over u.wf w _)).mpr t
        exact .ext j s (h.preserve (h.laws.over u.wf w _) (.sym a) (h.laws.boundary u.wf j s) r)

end Consistent
end
end RSTT.Simplicial.Split.Geometry
