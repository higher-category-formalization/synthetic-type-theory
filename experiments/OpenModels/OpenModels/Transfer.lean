import OpenModels.Comparison
import OpenModels.Demands

/-!
# RS 5.5 on the user's input type

Diagram values in the target theorem live in K itself, at its original
universe level. Only the intermediate interpretation uses large PER
quotients. Both directions go through the body of RS 5.5 replayed in C
with parameters.
-/
namespace RSTT.OpenSemantics.Graph.Transfer
open OpenOrdinary Interpretation Simplicial Simplicial.OpenSegal

noncomputable section
universe u v w
variable {M : Interpretation.{u} sig} {G : Ground.{v}} {K : Type w}
  {n m : Nat} {B : Base theory n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {ρ : M.Env n} {γ : Store M G m}
  {I : Cube sig}

abbrev Diagrams (M : Interpretation sig) (D : Shape I) (K : Type w) :=
  (x : Val M.Carrier) → M.Contains D x → K

def hornRestriction (ok : M.Models theory) (K : Type w)
    (a : Diagrams M triangle K) : Diagrams M horn₂₁ K :=
  fun x p => a x (ok.inclusion horn₂₁InSimplex p)

variable (ok : M.Models theory) (ctx : Valid B Γ ρ γ γ) (t : IsType B Γ A)
  (q : Comparison (formed ok ctx t).per K)

/-- The comparison is on the actual map, identified by the application
of a typed restriction to each coded diagram. -/
theorem commutes (a : Diagrams M triangle K) :
    action ok ctx t (stages t).projection.map (fun x p => q.into (a x p)) =
      fun x p => q.into (hornRestriction ok K a x p) := by
  rw [Segal.action_eq]
  rfl

def toNative (e : Segal.Evidence ok ctx t) : Inverse (hornRestriction ok K) := by
  let h := Segal.inverse ok ctx t e
  refine ⟨fun k x p => q.out (h.inv (fun i u => q.into (k i u)) x p), ?_, ?_⟩
  · intro a
    have eq : h.inv (fun x p => q.into (hornRestriction ok K a x p)) =
        fun x p => q.into (a x p) := h.left (fun x p => q.into (a x p))
    funext x p
    exact (congrArg (fun f => q.out (f x p)) eq).trans (q.out_into _)
  · intro k
    funext x p
    have eq := h.right (fun x p => q.into (k x p))
    exact (congrArg (fun f => q.out (f x p)) eq).trans (q.out_into _)

def fromNative (h : Inverse (hornRestriction ok K)) :
    Segal.Evidence ok ctx t := by
  apply Segal.unrestricted ok ctx t
  refine ⟨fun k x p => q.into (h.inv (fun i u => q.out (k i u)) x p), ?_, ?_⟩
  · intro a
    have eq := h.left (fun x p => q.out (a x p))
    funext x p
    exact (congrArg (fun f => q.into (f x p)) eq).trans (q.into_out _)
  · intro k
    have eq := h.right (fun x p => q.out (k x p))
    funext x p
    exact (congrArg (fun f => q.into (f x p)) eq).trans (q.into_out _)

include q in
theorem criterion :
    Nonempty (Segal.Evidence ok ctx t) ↔ Nonempty (Inverse (hornRestriction ok K)) :=
  ⟨fun ⟨e⟩ => ⟨toNative ok ctx t q e⟩, fun ⟨h⟩ => ⟨fromNative ok ctx t q h⟩⟩

variable (wf : WFContext B Γ) (i : Nat)

/-- Xᵢ in any valid context. -/
theorem baseCriterion :
    Nonempty (Segal.Evidence ok ctx (.domainF i wf)) ↔
      Nonempty (Inverse (hornRestriction ok (G.X i))) :=
  criterion ok ctx _ (Display.base i _)

/-- Yᵢ(x) for any interpreted argument at any substitution. -/
theorem fiberCriterion {a : Tm sig n m} (d : HasType B Γ a (.domain i)) (x : G.X i)
    (atX : term ρ γ a = Display.input i x) :
    Nonempty (Segal.Evidence ok ctx (.fiberF d)) ↔
      Nonempty (Inverse (hornRestriction ok (G.Y i x))) :=
  criterion ok ctx _ (Display.specialized i x atX _)

/-- The comparison also applies to a dependent product, with its entire
ordinary Lean function type supplied as an argument. -/
theorem productCriterion :
    Nonempty (Segal.Evidence ok ctx (Display.formed wf i)) ↔
      Nonempty (Inverse (hornRestriction ok ((x : G.X i) → G.Y i x))) :=
  criterion ok ctx _ (Display.product i _)

end
end RSTT.OpenSemantics.Graph.Transfer
