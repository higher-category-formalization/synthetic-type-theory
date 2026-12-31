import FlatParameters.TriangleAssemblySides

namespace RSTT.FlatParameters.Derivation.TriangleAssembly
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open RelativeGluing (Map Product Glue productTyped glueTyped)
open Triangle39 (base square pull back baseTyped squareTyped pullTyped backTyped)
open GlueSquares (low high through output maps)
open Glue36.Applied (atAxisTyped alphaTyped choices choicesTyped)
open Categories (four coherent)
open GlueLift (Preserves)
open MarkedRows (pulled pulledTyped)
open TotalContraction (onTotal Detects)
open GluingHorn.LocalCut (localUnary)
variable {Γ : Env} {x a b c d f g h k l m n p r t u v w y e : Expr}
variable {i j o z : Expr}

open Triangle39 (a₂ a₂Typed w₀ w₁ w₀Typed w₁Typed lowRow highRow lowFour)

open RelativeGluing (mapping)
variable (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
    (hw : Judges Γ w (coherent (base x) a))
include hx ha hw
theorem conditionAtTyped (hu : Judges Γ u x) (ht : Judges Γ t (.basic .interval)) :
    Judges Γ (conditionAt x a w u t) (.univ 0) := by
  have z : Judges Γ (.pack (Product x) u t) (Product x) :=
    Cocart.putTyped hx (Judges.basic .interval) hu ht
  have r := choiceTyped hx ha hw
  have l := w₀Typed hx ha hw
  have m := Triangle39.gTyped hx ha (w₁Typed hx ha hw)
  have a' := axes hx ha r
  have h := (row hx ha r l).2.2.2.2
  have d := a₂Typed hx ha
  have s := (forms hx ha r l d m).1
  exact conditionTyped (a'.1.applyFn z) ((pulledTyped hx d).applyFn z)
    (mapping a'.2.2 z) (mapping s z) (mapping h z) (mapping (Triangle39.shiftTyped hx ha) z)

theorem normalFour (hl : Judges Γ l (localUnary 0)) (hu : Judges Γ u (four (base x) a)) :
    ∃ d, Judges Γ d (four (base x) (normal x a w)) := by
  obtain ⟨_,t⟩ := Triangle39.lowFour hx ha hu
  obtain ⟨_,b⟩ := Triangle39.a₂Four hx ha hu
  have q := w₁Typed hx ha hw
  obtain ⟨_,e⟩ := Triangle39.gPreserves hx ha hu q
  exact classify hx ha (choiceTyped hx ha hw) (w₀Typed hx ha hw) (a₂Typed hx ha)
    (Triangle39.gTyped hx ha q) hl t b e

end RSTT.FlatParameters.Derivation.TriangleAssembly
