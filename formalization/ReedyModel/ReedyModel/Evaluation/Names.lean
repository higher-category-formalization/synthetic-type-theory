import ReedyModel.Action
import Diagrams.Geometry.Shape

/-!
# Names over open environments

Names are computed recursively by the five formation rules. The two
calls to term evaluation are at specified semantic types. An extension
uses the larger face to form its family and the smaller one to check
the boundary against the restricted family.
-/
namespace RSTT.Simplicial.Split.Geometry
open Ordinary Descent Transfer Transfer.Double Families
noncomputable section
universe u

structure Assignment (B : Base theory.bare n) (m : Nat) (X : Double.{u}) where
  pts : Hom X (Geometry.base.{u} B)
  vars : Fin m → Element admissible X

variable {n m k l : Nat} {B : Base theory.bare n} {U : Base theory.bare k}
  {X W : Double.{u}} {I : Cube sig} {φ ψ : Shape I}

namespace Assignment
variable (e : Assignment B m X)

def extend (A : TypeOver X) : Assignment B (m+1) A.total :=
  ⟨e.pts.comp A.projection,Fin.cases A.newest (fun i => (e.vars i).pull A.projection)⟩

def over (ψ : Shape I) : Assignment (B.over ψ) m (prod X (geo ψ)) :=
  ⟨enter e.pts ψ,fun i => (e.vars i).pull (fst _ _)⟩

def pull (g : Hom W X) : Assignment B m W :=
  ⟨e.pts.comp g,fun i => (e.vars i).pull g⟩

theorem extend_pull (A : TypeOver X) (g : Hom W X) :
    (e.extend A).pull (lift A.d.p A.name g) = (e.pull g).extend (A.pull g) := by
  refine congrArg (Assignment.mk _) (funext fun i => ?_)
  cases i using Fin.cases <;> rfl

theorem over_pull (ψ : Shape I) (g : Hom W X) :
    (e.over ψ).pull (Families.over g (geo ψ)) = (e.pull g).over ψ := rfl

end Assignment

abbrev Evaluation := ∀ {n m} {B : Base theory.bare n} {X : Double.{u}}, Assignment B m X →
  Tm sig n m → (A : TypeOver X) → A.Value → Prop

inductive Named (R : Evaluation.{u}) :
    {n m : Nat} → {B : Base theory.bare n} → {X : Double.{u}} →
    Assignment B m X → Ty sig n m → TypeOver X → Prop where
  | unit : Named R e .unit (TypeOver.unit _)
  | path : Named R e A T → R e a T s → R e b T t →
      Named R e (.path A a b) (T.identity s t)
  | pi : Named R e A T → Named R (e.extend T) P Z → Named R e (.pi A P) (T.pi Z)
  | sigma : Named R e A T → Named R (e.extend T) P Z → Named R e (.sigma A P) (T.sigma Z)
  | ext {n m : Nat} {B : Base theory.bare n} {X : Double.{u}} {e : Assignment B m X}
      {I : Cube sig} {φ ψ : Shape I} {P : Ty sig (n+1) m} {a : Tm sig (n+1) m} {Z : TypeOver (prod X (geo ψ))}
      (i : Shape.Inclusion theory φ ψ) {b : (Z.pull (Families.base X (embed i))).Value} :
      Named R (e.over ψ) P Z → R (e.over φ) a (Z.pull (Families.base X (embed i))) b →
      Named R e (.ext φ ψ P a) (TypeOver.extension i Z b)

variable {e : Assignment B m X} {A : Ty sig n m} {T V : TypeOver X}
  {R : Evaluation.{u}}

theorem Named.display (p : Named R e A T) : T.d = Layout.ofTy A := by
  induction p with
  | unit => rfl
  | path _ _ _ ih => rw [← Layout.path_eq, Layout.ofTy, ih]
  | pi _ _ ih jh => rw [← Layout.pi_eq, Layout.ofTy, ih, jh]
  | sigma _ _ ih jh => rw [← Layout.sigma_eq, Layout.ofTy, ih, jh]
  | ext i _ _ ih => rw [← Layout.extension_eq, Layout.ofTy, ih]

/-- The reader only compares terms at displays that occur in the
syntax. No condition is needed at an arbitrary extra display. -/
def Presented (T : TypeOver X) : Prop :=
  ∃ (n m : Nat) (A : Ty sig n m), T.d = Layout.ofTy A

theorem Named.presented (p : Named R e A T) : Presented T := ⟨_,_,A,p.display⟩

theorem Presented.pull (p : Presented T) (g : Hom W X) : Presented (T.pull g) := p

def Functional (R : Evaluation.{u}) :=
  ∀ {n m} {B : Base theory.bare n} {X : Double.{u}} {e : Assignment B m X}
    {a T s t}, Presented T → R e a T s → R e a T t → s = t

theorem Named.unique (h : Functional R) (p : Named R e A T) (q : Named R e A V) :
    T = V := by
  induction p with
  | unit => cases q; rfl
  | path _ x y ih =>
    cases q with
    | path t z w => cases ih t; cases h t.presented x z; cases h t.presented y w; rfl
  | pi _ _ ih jh =>
    cases q with
    | pi t z => cases ih t; cases jh z; rfl
  | sigma _ _ ih jh =>
    cases q with
    | sigma t z => cases ih t; cases jh z; rfl
  | ext i _ x ih =>
    cases q with
    | ext j t y => cases ih t; cases h (t.presented.pull _) x y; rfl

def Natural (R : Evaluation.{u}) :=
  ∀ {n m} {B : Base theory.bare n} {X W : Double.{u}} {e : Assignment B m X}
    {a T t}, R e a T t → ∀ g : Hom W X, R (e.pull g) a (T.pull g) (t.pull g)

theorem Named.pull (h : Natural R) (p : Named R e A T) (g : Hom W X) :
    Named R (e.pull g) A (T.pull g) := by
  induction p generalizing W with
  | unit => exact .unit
  | path _ x y ih => exact .path (ih g) (h x g) (h y g)
  | pi _ _ ih jh =>
    rw [← TypeOver.pi_pull]
    refine .pi (ih g) ?_
    rw [← Assignment.extend_pull]
    exact jh _
  | sigma _ _ ih jh =>
    rw [← TypeOver.sigma_pull]
    refine .sigma (ih g) ?_
    rw [← Assignment.extend_pull]
    exact jh _
  | ext i _ x ih =>
    rw [← TypeOver.extension_pull]
    exact .ext i (ih (Families.over g _)) (h x (Families.over g _))

end
end RSTT.Simplicial.Split.Geometry
