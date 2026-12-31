import FlatParameters.TriangleAssemblyCondition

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

def ComponentRule := ∀ {Γ : Env} {x a u w z i : Expr}, Judges Γ x (.univ 1) →
  Judges Γ a ((base x).fn (.univ 0)) → Judges Γ u (four (base x) a) →
  Judges Γ w (coherent (base x) a) → Judges Γ z x → Judges Γ i (.basic .interval) →
  ∃ p, Judges Γ p (conditionAt x a w z i)

theorem byPoint (test : ComponentRule) (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
    (hw : Judges Γ w (coherent (base x) a))
    (hu : Judges Γ u (four (base x) a)) :
    ∃ p, Judges Γ p (condition x a w) := by
  have g := Triangle39.gTyped hx ha (w₁Typed hx ha hw)
  apply byComponents (g:=finalEdge x a w) hx ha (choiceTyped hx ha hw) (w₀Typed hx ha hw)
    (a₂Typed hx ha) g (Triangle39.shiftTyped hx ha)
  let y := Product x
  have c := hw.wk y
  have d := hu.wk y
  rw [wk_subst (coherent _ _),Glue36.Applied.subCoherent,Triangle39.sub_base,← wk_subst,← wk_subst] at c
  rw [SmallNames.wk_four,Triangle39.wkBase] at d
  have z := Judges.here (Γ:=Γ) (a:=Product x)
  rw [Triangle39.wkProd] at z
  have q := test (hx.wk y) (Triangle39.wkFamily ha y) d c z.fst z.snd
  simpa only [Env.bind,y,conditionAt,wk_subst,sub_over,sub_left,sub_final,Triangle39.sub_shift] using q

theorem reduction (hl : Judges Γ l (localUnary 0))
    (a4 : Judges Γ e (Glue36.A4.four 0)) (a5 : Detects 1)
    (a6 : Detection.SeparatesAt 1 (fun Δ z => ∃ k, Judges Δ k z))
    (hx : Judges (Γ.lock .flat) x (.univ 1))
    (ha : Judges (Γ.lock .flat) a ((base x).fn (.univ 0)))
    (hu : Judges Γ u (four (base x) a))
    (hw : Judges (Γ.lock .flat) w (coherent (base x) a))
    (hp : Judges Γ p (condition x a w)) :
    ∃ d, witness Γ x a w d ∧ Judges Γ d (maps (base x) a (normal x a w)) := by
  have b := hx.fromLock
  have c := ha.fromLock
  have e := hw.fromLock
  obtain ⟨_,q⟩ := Triangle39.pullFour b c hu
  obtain ⟨_,r⟩ := Triangle39.lowFour b c hu
  obtain ⟨_,j⟩ := Triangle39.shiftTotal b c
  exact assemble hl a4 a5 a6 hx ha (choiceTyped hx ha hw) (w₀Typed hx ha hw)
    q r (a₂Typed b c) (Triangle39.gTyped b c (w₁Typed b c e)) (Triangle39.shiftTyped b c) j hp

end RSTT.FlatParameters.Derivation.TriangleAssembly
