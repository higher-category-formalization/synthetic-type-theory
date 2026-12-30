import ReedyModel.Evaluation.Moves
/-!
# Type formation from the endpoint and boundary readings

A legal environment interprets each lookup at its actual dependent
type. In the formation induction the two binder cases require two
different weakenings. The boundary needs a third change of environment.
-/
namespace RSTT.Simplicial.Split.Geometry
open Ordinary Descent Transfer Transfer.Double Families
noncomputable section
universe u
variable {n m k l : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
  {X : Double.{u}} {I : Cube sig} {φ ψ : Shape I}
  {e : Assignment B m X} {R : Evaluation.{u}} {A : Ty sig n m} {T : TypeOver X}

def Legal (R : Evaluation.{u}) (Γ : Ctx sig n m) (e : Assignment B m X) :=
  ∀ i, Named R e (Γ.lookup i) (e.vars i).type

structure Laws (R : Evaluation.{u}) : Prop extends Weakening R where
  sub : Substitute R
  unique : Functional R

namespace Laws
variable (h : Laws R)
include h

theorem drop (w : WF B.cube B.faces) (T : TypeOver X) :
    Move R e (e.extend T) Point.var .shift T.projection :=
  ⟨⟨.id w,rfl⟩,fun i => h.var _ i.succ⟩

theorem snoc (w : WF B.cube B.faces) (d : Legal R Γ e) (t : Named R e A T) :
    Legal R (Γ.snoc A) (e.extend T) := by
  intro i
  have p {a Z} (k : Named R e a Z) : Named R (e.extend T) (a.sub .shift) (Z.pull T.projection) := by
    have j := k.substitute h.toWeakening h.sub (h.drop w T)
    rw [Ty.ps_id] at j
    exact j
  cases i using Fin.cases with
  | zero =>
    change Named R (e.extend T) (A.sub .shift) T.newest.type
    have u : T.newest.type = T.pull T.projection := Split.model.tp_q T
    rw [u]
    exact p t
  | succ i => exact p (d i)

theorem enter (w : WF B.cube B.faces) (ψ : Shape I) :
    Move R e (e.over ψ) .weaken Tm.var (fst _ _) :=
  ⟨⟨.enter w ψ,rfl⟩,fun i => h.var _ i⟩

theorem over (w : WF B.cube B.faces) (d : Legal R Γ e) (ψ : Shape I) :
    Legal R (Γ.ps .weaken) (e.over ψ) := by
  intro i
  have k := (d i).substitute h.toWeakening h.sub (h.enter w ψ)
  rw [Ty.sub_id] at k
  rw [Ctx.lookup_ps]
  exact k

theorem restrict (w : WF B.cube B.faces) (i : Shape.Inclusion theory φ ψ) :
    Move R (e.over ψ) (e.over φ) Point.var Tm.var (Families.base X (embed i)) := by
  refine ⟨⟨.restrict w i,?_⟩,fun j => h.var _ j⟩
  apply Hom.ext; intro m k z
  apply Subtype.ext; funext j
  cases j using Fin.cases <;> rfl

theorem boundary {A Z} (w : WF B.cube B.faces) (i : Shape.Inclusion theory φ ψ)
    (d : Named R (e.over ψ) A Z) :
    Named R (e.over φ) A (Z.pull (Families.base X (embed i))) := by
  have u := d.substitute h.toWeakening h.sub (h.restrict w i)
  rw [Ty.ps_id,Ty.sub_id] at u
  exact u

end Laws

def Total (R : Evaluation.{u}) :=
  ∀ {n m} {B : Base theory.bare n} {Γ : Ctx sig n m} {X : Double.{u}} {e : Assignment B m X}
    {a A T}, Legal R Γ e → HasType B Γ a A → Named R e A T → ∃ s, R e a T s

theorem form (h : Laws R) (t : Total R) {n m} {B : Base theory.bare n} {Γ : Ctx sig n m}
    {X : Double.{u}} {e : Assignment B m X} {A : Ty sig n m}
    (v : Legal R Γ e) (d : IsType B Γ A) : ∃ T, Named R e A T :=
  match d with
  | .symbolF e _ _ _ => by simp [Theory.bare] at e
  | .unitF _ => ⟨_,.unit⟩
  | .pathF j x y => by
    obtain ⟨_,p⟩ := form h t v j
    obtain ⟨_,s⟩ := t v x p
    obtain ⟨_,r⟩ := t v y p
    exact ⟨_,.path p s r⟩
  | .piF j k => by
    obtain ⟨_,p⟩ := form h t v j
    obtain ⟨_,q⟩ := form h t (h.snoc j.regular.ctx.wf v p) k
    exact ⟨_,.pi p q⟩
  | .sigmaF j k => by
    obtain ⟨_,p⟩ := form h t v j
    obtain ⟨_,q⟩ := form h t (h.snoc j.regular.ctx.wf v p) k
    exact ⟨_,.sigma p q⟩
  | .extF i w j x => by
    obtain ⟨_,p⟩ := form h t (h.over w.wf v _) j
    obtain ⟨_,s⟩ := t (h.over w.wf v _) x (h.boundary w.wf i p)
    exact ⟨_,.ext i p s⟩

end
end RSTT.Simplicial.Split.Geometry
