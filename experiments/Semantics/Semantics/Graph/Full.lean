import Semantics.Graph.Small

/-!
# Full ordinary Π in the small-demand model

Each representative of a typed value can be identified up to its PER
by a single small observation test. For an ordinary function this test
uses one result test per input class. Each token of a result test is
witnessed by a specific application demand. The entire set of these
witnesses fits in another small demand.
-/
namespace RSTT.Semantics.Graph
open RSTT.Ordinary RSTT.Interpretation
open Relative (push tail push_tail pull_weaken pull_lift pull_single)
universe u v
variable {S : Signature} {T : Theory S} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m k l i j : Nat} {I : Cube S}

noncomputable section
open Classical

variable {ρ : M.Env n} {γ : Store M G m} {A : Ty S n m} {P : Ty S n (m+1)}

def tagged (d : Demand M G) (f : Token M G → Token M G) : Demand M G :=
  ⟨d.Index, f ∘ d.get, d.finite⟩

def gather (full : G.finiteOnly = false) {K : Type (max u v)} (J : K → Type (max u v))
    (f : (i : K) → J i → Token M G) : Demand M G :=
  ⟨Σ i, J i, fun p => f p.1 p.2, fun h => False.elim (Bool.noConfusion (full.symm.trans h))⟩

theorem Good.isolated {n m : Nat} {ρ : M.Env n} {γ : Store M G m} {A : Ty S n m}
    (h : Good ρ γ γ A) (full : G.finiteOnly = false) : Isolated (rel ρ γ A) := by
  match A with
  | .unit => exact isolated_unit ρ γ
  | .path A a b => exact isolated_path ρ γ A a b
  | .sigma A P =>
    intro x hx
    obtain ⟨l,u,k⟩ := isolated h.1 full _ hx.1
    obtain ⟨r,v,q⟩ := isolated (h.2 _ _ hx.1) full _ hx.2
    refine ⟨(tagged l .left).sum (tagged r .right), ?_, ?_⟩
    · rintro (i|i)
      · exact u i
      · exact v i
    · intro y hy e
      have a := k _ hy.1 (fun i => e (.inl i))
      have b := hy.2
      rw [← (h.2 _ _ a).same] at b
      exact ⟨a, q _ b (fun i => e (.inr i))⟩
  | .ext φ ψ A a =>
    intro x hx
    let J := ULift.{v} {i // M.Contains ψ i}
    have ih := fun i : J => isolated (h.2.1 _ i.down.property) full _ (hx.1 _ i.down.property)
    let d := fun i => choose (ih i)
    have test := fun i => choose_spec (ih i)
    refine ⟨gather full (fun i => (d i).Index) (fun i j => .atPt i.down.val ((d i).get j)),
      (fun p => (test p.1).1 p.2), ?_⟩
    intro y hy e
    refine ⟨?_, hx.2⟩
    intro s hs
    let i : J := ⟨⟨s,hs⟩⟩
    exact (test i).2 _ (hy.1 s hs) (fun j => e ⟨i,j⟩)
  | .pi A P =>
    intro f hf
    let c := h.1.cover
    have ih := fun i => isolated (h.2 _ _ (c.valid i)) full _ (hf _ _ (c.valid i))
    let d := fun i => choose (ih i)
    have test := fun i => choose_spec (ih i)
    let demand := fun i j => choose ((test i).1 j)
    have r := fun i j => choose_spec ((test i).1 j)
    refine ⟨gather full (fun i => (d i).Index)
      (fun i j => .arrow (demand i j) ((d i).get j)), (fun p => (r p.1 p.2).1), ?_⟩
    intro g hg e
    apply on_cover h c hf hg
    intro i
    apply (test i).2 _ (hg _ _ (c.valid i))
    exact fun j => ⟨demand i j, e ⟨i,j⟩, (r i j).2⟩
termination_by structural A

/-- Every external dependent function is represented, uniquely on the
PER quotient. The index of the product can itself be any formed type. -/
theorem full_product (h : Good ρ γ γ (.pi A P)) (full : G.finiteOnly = false)
    (F : Functions.Target h) :
    ∃ f, Functions.evaluate h f = F ∧ ∀ g, Functions.evaluate h g = F → g = f := by
  let j := h.1.isolated full
  have k := Functions.evaluate_realize h j F
  exact ⟨Functions.realize h j F, k, fun g e => Functions.injective h _ _ (e.trans k.symm)⟩

end
end RSTT.Semantics.Graph
