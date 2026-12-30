import FlatParameters.IteratedGlueBridge

/-! Iterating the one-interval gluing theorem over the first product base. -/
namespace RSTT.FlatParameters.Derivation.IteratedGlue
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open RelativeGluing (Map sub_Map Product sub_Product productTyped Glue glueTyped sub_Glue)
open GlueLift (Preserves)
open Glue36.Applied (subPreserves)
open Promotion.DiagramTest (P pTyped)
variable {Γ : Env} {x y a b c f g h u v w t k z : Expr} {i j : Nat}

open MarkedRows (pulled pulledTyped)
open Categories (four)
def π₂ (x a b c f g : Expr) :=
  MarkedRows.project (Product x) (B₀ x a b f) (pulled x c) (bridge x a b f g)

theorem sub_π₂ (s : Sub) (x a b c f g : Expr) :
    sub s (π₂ x a b c f g) = π₂ (sub s x) (sub s a) (sub s b) (sub s c) (sub s f) (sub s g) := by
  rw [π₂,MarkedRows.sub_project,sub_Product,sub_B₀,MarkedRows.sub_pulled,sub_bridge]; rfl

theorem projectionTyped (hx : Judges Γ x (.univ i)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hc : Judges Γ c (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b)) (hg : Judges Γ g (Map x b c)) :
    Judges Γ (π₂ x a b c f g) (Map (Product (Product x)) (B₁ x a b c f g)
      (pulled (Product x) (pulled x c))) :=
  MarkedRows.projectTyped (productTyped hx) (glueTyped hx ha hb hf)
    (pulledTyped hx hc) (bridgeTyped hx ha hb hc hf hg)

section
variable {l s : Expr}
variable (hl : Judges Γ l (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hc : Judges Γ c (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b)) (hg : Judges Γ g (Map x b c))
    (hu : Judges Γ u (four x a)) (hv : Judges Γ v (four x b)) (hw : Judges Γ w (four x c))
    (hs : Judges Γ s (Preserves x a b f)) (ht : Judges Γ t (Preserves x b c g))
include hl hx ha hb hc hf hg hu hv hw hs ht

theorem classified :
    (∃ d, Judges Γ d (four (Product (Product x)) (B₁ x a b c f g))) ∧
    (∃ e, Judges Γ e (Preserves (Product (Product x)) (B₁ x a b c f g)
      (pulled (Product x) (pulled x c)) (π₂ x a b c f g))) := by
  obtain ⟨⟨_,u₀⟩,⟨_,p₀⟩⟩ := MarkedRows.classified hl hx ha hb hf hu hv hs
  obtain ⟨_,u₂⟩ := MarkedRows.pulledFour hx hc hw
  exact MarkedRows.classified hl (productTyped hx) (glueTyped hx ha hb hf)
    (pulledTyped hx hc) (bridgeTyped hx ha hb hc hf hg) u₀ u₂
    (bridgePreserves hx ha hb hc hf hg p₀ ht)

theorem restriction (hy : Judges Γ y (.univ 1)) (hk : Judges Γ k (y.fn (Product (Product x)))) :
    ∃ d, Judges Γ d (four y (after y (B₁ x a b c f g) k)) := by
  obtain ⟨_,z⟩ := (classified hl hx ha hb hc hf hg hu hv hw hs ht).1
  have q := typed hx ha hb hc hf hg
  exact MarkedRows.reindexFour (productTyped (productTyped hx)) hy q hk (hy.after q hk)
    (.refl _) z
end
end RSTT.FlatParameters.Derivation.IteratedGlue
