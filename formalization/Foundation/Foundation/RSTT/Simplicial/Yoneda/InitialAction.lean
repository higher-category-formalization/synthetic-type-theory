import Foundation.RSTT.Simplicial.Covariant.Naturality

/-!
# Transport as a map on a single hom

The map is an ordinary lambda. For the fiber comparison it suffices
to know the same computation on a generic arrow, allowing a particular
component of a family map to be substituted for this lambda.
-/
namespace RSTT.Simplicial.Segal.InitialFiber

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k a b c d u v r : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n} {I : Cube sig} {K : Shape I}
  {P Q : Ty sig n (m+1)}

def transportMap (c u : Tm sig n m) :=
  Tm.lam (action (c.sub TSub.shift) (.var 0) (u.sub TSub.shift))

theorem transportMap_sub (c u : Tm sig n m) (σ : TSub sig n m l) :
    (transportMap c u).sub σ = transportMap (c.sub σ) (u.sub σ) := by
  rw [transportMap, Tm.sub, action_sub, Tm.shift_sub, Tm.shift_sub]
  rfl

theorem transportMap_ps (c u : Tm sig n m) (ρ : PSub sig n l) :
    (transportMap c u).ps ρ = transportMap (c.ps ρ) (u.ps ρ) := by
  rw [transportMap, Tm.ps, action_ps, Tm.mixed, Tm.mixed]
  rfl

def generic (X : HasType B Γ x A) (Y : HasType B Γ y A) :
    Edge B (Γ.snoc (hom A x y)) (A.sub TSub.shift) (x.sub TSub.shift)
      (y.sub TSub.shift) (.var 0) :=
  let t := homForm X Y
  ⟨X.wk t,Y.wk t,by rw [← hom_sub]; exact t.newest⟩

def wkVal (U : HasType B Γ u (fiberAt P x)) (T : IsType B Γ D) :
    HasType B (Γ.snoc D) (u.sub TSub.shift)
      (fiberAt (P.sub (TSub.lift TSub.shift)) (x.sub TSub.shift)) := by
  rw [fiberAt, ← Ty.inst_sub]
  exact U.wk T

variable (c : Covariant B Γ A P) (X : HasType B Γ x A) (U : HasType B Γ u (fiberAt P x))
  (Y : HasType B Γ y A)
include c X U Y

def actionBody : HasType B (Γ.snoc (hom A x y))
    (action (c.proof.term.sub TSub.shift) (.var 0) (u.sub TSub.shift))
    ((fiberAt P y).sub TSub.shift) := by
  let t := homForm X Y
  rw [fiberAt, Ty.inst_sub]
  exact (c.wk t).act (generic X Y) (wkVal U t)

def actionTyped :
    HasType B Γ (transportMap c.proof.term u) ((hom A x y).arrow (fiberAt P y)) :=
  .lam (homForm X Y) (actionBody c X U Y)

def actionBeta :
    TmEq B (Γ.snoc (hom A x y)) (transportMap c.proof.term u).expand
      (action (c.proof.term.sub TSub.shift) (.var 0) (u.sub TSub.shift))
      ((fiberAt P y).sub TSub.shift) :=
  (actionBody c X U Y).expandLam

def actionAt (F : HasType B Γ f (hom A x y)) :
    TmEq B Γ (.app (transportMap c.proof.term u) f) (action c.proof.term f u) (fiberAt P y) := by
  have e := Derivation.piBeta (homForm X Y) (actionBody c X U Y) F
  rw [Ty.drop_inst, action_sub, Tm.drop_inst, Tm.drop_inst] at e
  exact e

end RSTT.Simplicial.Segal.InitialFiber
