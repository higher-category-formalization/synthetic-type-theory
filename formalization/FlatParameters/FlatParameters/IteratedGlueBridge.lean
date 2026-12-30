import FlatParameters.IteratedGluePreservation
import FlatParameters.MarkedReindex

/-! The second gluing map is the first projection followed by the reindexed second map. -/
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

open MarkedRows (pulled pulledTyped sub_pulled sub_project)
def B₀ (x a b f : Expr) := Glue x a b f
def bridge (x a b f g : Expr) :=
  comp (Product x) (B₀ x a b f) (pulled x g) (MarkedRows.project x a b f)
def B₁ (x a b c f g : Expr) :=
  Glue (Product x) (B₀ x a b f) (pulled x c) (bridge x a b f g)

theorem sub_B₀ (s : Sub) (x a b f : Expr) :
    sub s (B₀ x a b f) = B₀ (sub s x) (sub s a) (sub s b) (sub s f) :=
  sub_Glue _ _ _ _ _
theorem sub_bridge (s : Sub) (x a b f g : Expr) :
    sub s (bridge x a b f g) = bridge (sub s x) (sub s a) (sub s b) (sub s f) (sub s g) := by
  rw [bridge,sub_comp,sub_Product,sub_B₀,sub_pulled,sub_project]; rfl
theorem sub_B₁ (s : Sub) (x a b c f g : Expr) :
    sub s (B₁ x a b c f g) = B₁ (sub s x) (sub s a) (sub s b) (sub s c) (sub s f) (sub s g) := by
  rw [B₁,sub_Glue,sub_Product,sub_B₀,sub_pulled,sub_bridge]; rfl

theorem pulledBeta (x g z : Expr) :
    Conv (.two .app (pulled x g) z) (.two .app g (.one .fst z)) := by
  apply Conv.trans .beta
  simp only [RelativeGluing.atFirst,Expr.subst,Expr.sub_wk]; exact .refl _
theorem projectBeta (x a b f z t : Expr) : Conv (evaluate (MarkedRows.project x a b f) z t) (.one .fst t) := by
  apply Conv.trans (.two .beta (.refl _))
  rw [Expr.subst]
  exact .beta
theorem bridgeBeta (x a b f g z t : Expr) :
    Conv (evaluate (bridge x a b f g) z t) (evaluate g (.one .fst z) (.one .fst t)) :=
  .trans (compBeta _ _ _ _ _ _) (.two (pulledBeta _ _ _) (projectBeta _ _ _ _ _ _))

variable (hx : Judges Γ x (.univ i)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hc : Judges Γ c (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b)) (hg : Judges Γ g (Map x b c))
include hx ha hb hc hf hg

theorem bridgeTyped : Judges Γ (bridge x a b f g) (Map (Product x) (B₀ x a b f) (pulled x c)) :=
  compTyped (productTyped hx) (glueTyped hx ha hb hf) (MarkedRows.projectTyped hx ha hb hf)
    (firstMap hx hb hc hg)
theorem typed : Judges Γ (B₁ x a b c f g) ((Product (Product x)).fn (.univ 0)) :=
  glueTyped (productTyped hx) (glueTyped hx ha hb hf) (pulledTyped hx hc)
    (bridgeTyped hx ha hb hc hf hg)

theorem bridgePreserves (hu : Judges Γ u (Preserves (Product x) (B₀ x a b f)
      (pulled x b) (MarkedRows.project x a b f))) (hv : Judges Γ v (Preserves x b c g)) :
    Judges Γ (composition (Product x) (B₀ x a b f) (MarkedRows.project x a b f) u (overFirst x v))
      (Preserves (Product x) (B₀ x a b f) (pulled x c) (bridge x a b f g)) :=
  compose (productTyped hx) (glueTyped hx ha hb hf) (pulledTyped hx hb) (pulledTyped hx hc)
    (MarkedRows.projectTyped hx ha hb hf) (firstMap hx hb hc hg) hu (pullFirst hx hb hc hg hv)
end RSTT.FlatParameters.Derivation.IteratedGlue
