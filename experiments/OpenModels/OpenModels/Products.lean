import OpenModels.Instantiation
import OpenCopy.Simplicial.Segal.Explicit
import OpenModels.WeakFunext

/-!
# Transporting RS 5.6 through the parameter semantics

Combine the internal map of 5.6 with the forward and backward maps
of 5.5. The resulting ordinary Lean function turns pointwise inverses
of restriction into an inverse on all dependent functions.
-/
namespace RSTT.OpenSemantics.Graph
open OpenOrdinary Interpretation Simplicial Simplicial.OpenSegal
open Relative (push)
universe u v w
variable {M : Interpretation.{u} sig} {G : Ground.{v}}
  {n m : Nat} {B : Base theory n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {P : Ty sig n (m+1)}
  {ρ : M.Env n} {γ : Store M G m}

noncomputable section

namespace Products
variable (ok : M.Models theory) (ctx : Valid B Γ ρ γ γ)
  (a : IsType B Γ A) (p : IsType B (Γ.snoc A) P)

include ok ctx p in
/-- The axiom instance is quantified over one free horn. -/
theorem premise :
    rel ρ γ (piAssumption A P) (lam fun _ => ordinaryCenters) (lam fun _ => ordinaryCenters) := by
  intro x y e
  rw [const_beta, const_beta]
  let t := Diagram.form horn₂₁ (.piF p.regular.ctx.openCtx.2 p)
  let h := formed ok ctx t
  let q := piPremiseFamily p
  have w := ctx.extend h (h.per.ll e)
  exact weak_realizer (formed ok w (.piF q.regular.ctx.openCtx.2 q))

/-- Interpret the actual proof with graph arguments for both premises. -/
def applyRule (d : Fiber (formed ok ctx (.piF a (segalForm p)))) :
    Segal.Evidence ok ctx (.piF a p) :=
  let h := sound ok (rule56Pi p).typed ctx
  let r := rel_arrow.mp h.2 _ _ (rep d).property
  (formed ok ctx (segalForm (.piF a p))).per.element
    (rel_arrow.mp r _ _ (premise ok ctx p))

/-- Isolation of the domain suffices to internalize the collection of
semantic evidence. The parameter domain has it even with finite demands. -/
def dependent (j : Isolated (rel ρ γ A))
    (f : (z : Fiber (formed ok ctx a)) →
      Segal.Evidence ok (ctx.extend (formed ok ctx a) (rep z).property) p) :
    Segal.Evidence ok ctx (.piF a p) :=
  applyRule ok ctx a p (Functions.realize (formed ok ctx (.piF a (segalForm p))) j f)

/-- All ordinary products in the small-demand model. -/
def all (full : G.finiteOnly = false)
    (f : (z : Fiber (formed ok ctx a)) →
      Segal.Evidence ok (ctx.extend (formed ok ctx a) (rep z).property) p) :
    Segal.Evidence ok ctx (.piF a p) :=
  dependent ok ctx a p ((formed ok ctx a).isolated full) f

end Products

namespace Instance
open Transfer
variable (ok : M.Models theory) (X : Type v) (Y : X → Type w)

/-- Each input to the theorem is an ordinary Lean map together with
its two inverse laws for the actual fiber of Y. -/
def assemble (f : ∀ x, Inverse (hornRestriction ok (Y x))) :
    ProductEvidence ok X Y := by
  let a := Derivation.domainF 0 wf
  let p := Derivation.fiberF generic
  let c := valid M (assignLift X Y)
  apply Products.dependent ok c a p (isolated_named _)
  intro z
  let x := Classical.choose (rep z).property
  have h := (Classical.choose_spec (rep z).property).1
  let v := c.extend (formed ok c a) (rep z).property
  let q := Display.specialized 0 x (a := .var 0) (γ := push (empty M (assignLift X Y)) (rep z).val)
    (ρ := (Fin.elim0 : M.Env 0)) h (formed ok v p).per
  let b : Y x.down → (assignLift X Y).Y 0 x := ULift.up
  exact fromNative ok v p (q.along b ⟨ULift.down, fun _ => rfl, fun _ => rfl⟩) (f x.down)

/-- The result lives entirely at the input universe levels. -/
def restrictionProduct (f : ∀ x, Inverse (hornRestriction ok (Y x))) :
    Inverse (hornRestriction ok ((x : X) → Y x)) := by
  let c := valid M (assignLift X Y)
  let p := Display.formed wf 0
  let lift : ((x : X) → Y x) → ((x : ULift.{w} X) → ULift.{v} (Y x.down)) :=
    fun s x => ⟨s x.down⟩
  let q := (Display.product 0 (formed ok c p).per).along lift
    ⟨fun t x => (t ⟨x⟩).down, fun _ => rfl, fun _ => rfl⟩
  exact toNative ok c p q (assemble ok X Y f)

/-- Identify the inverse obtained from internal proofs with the usual
pointwise construction by its inverse equations. -/
theorem restrictionProduct_at (f : ∀ x, Inverse (hornRestriction ok (Y x)))
    (d : Diagrams M horn₂₁ ((x : X) → Y x)) (x : X) :
    (fun t h => (restrictionProduct ok X Y f).inv d t h x) =
      (f x).inv (fun t h => d t h x) := by
  let k := restrictionProduct ok X Y f
  let a : Diagrams M triangle (Y x) := fun t h => k.inv d t h x
  have e : hornRestriction ok (Y x) a = fun t h => d t h x :=
    congrArg (fun u t h => u t h x) (k.right d)
  exact ((f x).left a).symm.trans (congrArg (f x).inv e)

end Instance
end
end RSTT.OpenSemantics.Graph
