import FlatParameters.Transport35Product

/-! Restrict coherence to the vertical lines without replacing the section. -/

namespace RSTT.FlatParameters.Derivation.Transport35
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

namespace Product

theorem linesBeta : Conv (Categories.coherent (B 5) (A 5)) (allLines X A 5) :=
  Conv.bind (.refl _) (.trans (.two (.refl _) .beta) .beta)
theorem startBeta : Conv (flowTy 5) chosen :=
  by
    have c : Conv (mapTo I A (along X H) 6) (vertical X A H 6) :=
      .bind (.refl _) (.two (.refl _) .beta)
    refine Conv.bind (.refl _) ?_
    exact convSub (s:=replaceAt 0 (mapTo I A (along X H) 6)) (t:=replaceAt 0 (vertical X A H 6))
      (by intro i; cases i with
          | zero => exact c
          | succ i => exact .refl _) (TT.hasLocal (free 0) 1)
theorem markBeta : Conv chosen (present 5) :=
  Conv.bind (.refl _) (.bind (.refl _) (.bind (.refl _) (.bind (.refl _)
    (.symm (.trans (.two .beta (.refl _)) .beta)))))

variable (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1)
include hn
theorem flow : Judges ((stage Γ n).bind (allLines X A 5)) (selected X H 6) (flowTy 6) := by
  refine ofOld (g:=allLines X A 5 :: scope n) ?_ (Extends.bind (extendsStage Γ n) _)
  rcases hn with rfl|rfl <;> exact TT.checked 140 (by decide +kernel)
theorem verticalTyped : Judges (stage Γ n) (verticals 5) chosen := by
  have h := (variableW Γ n).conv (linesAt Γ n hn) linesBeta
  have v : Judges (stage Γ n) (verticals 5) (flowTy 5) :=
    (flow Γ n hn).inst (μ:=.plain) h
  exact v.conv (liftSort Γ n hn) startBeta
theorem selectTyped : Judges (stage Γ n) (verticals 5) (present 5) :=
  (verticalTyped Γ n hn).conv (supplySort Γ n hn) markBeta

end Product
end RSTT.FlatParameters.Derivation.Transport35
