import FlatParameters.Glue36BaseFlat
import FlatParameters.Transport35Preserves
import FlatParameters.MarkedGluing

/-! Substitution of a family map preserving marked lines and of all product hypotheses. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Applied
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Transpose (add)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

theorem subPreserves (s : Sub) (x f g h : Expr) :
    sub s (Preserves x f g h) = Preserves (sub s x) (sub s f) (sub s g) (sub s h) := by
  unfold Preserves
  rw [MarkedRows.substituteGraph x f g h GlueLift.preservesBody (by decide +kernel),
      MarkedRows.substituteGraph _ _ _ _ GlueLift.preservesBody (by decide +kernel), sub_sub]
  apply MarkedRows.subAgree _ _ _ 4 (by decide +kernel)
  intro i hi
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | n+4 => omega

def withRezk (x a r : Expr) := add (family x a) r
def withInner (x a r v : Expr) := add (withRezk x a r) v
def stage (x a r v w : Expr) := add (withInner x a r v) w

variable {Γ : Env} {x a r v w : Expr}
theorem assignStage (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hr : Judges Γ r (Categories.pointRezk (Product x) a))
    (hv : Judges Γ v (Triangle.inner (Product x) a))
    (hw : Judges Γ w (Categories.coherent (Product x) a)) :
    SubOK (Transport35.Product.stage .empty 1) Γ (stage x a r v w) := by
  unfold Transport35.Product.stage Transport35.Product.base stage withInner withRezk family
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ w (sub (withInner x a r v) (Categories.coherent (Product (.var 3)) (.var 2)))
    rw [subCoherent,sub_Product]
    exact hw)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ v (sub (withRezk x a r) (Triangle.inner (Product (.var 2)) (.var 1)))
    rw [Cocart.subInner,sub_Product]
    exact hv)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ r (sub (family x a) (Categories.pointRezk (Product (.var 1)) (.var 0)))
    rw [Cocart.subR,sub_Product]
    exact hr)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact ha)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hx)
  intro i t ρ z
  cases z.1

end RSTT.FlatParameters.Derivation.Glue36.Applied
