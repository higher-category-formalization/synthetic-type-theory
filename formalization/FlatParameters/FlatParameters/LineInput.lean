import FlatParameters.LineFamily
import FlatParameters.LineAdmissible

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace LineInduction
open TotalContraction
open PowerSplit (lines send sub_lines sub_send)
open RelativeGluing (Map sub_Map)
open GlueLift (arrows applyGraph atBase atTarget)

open Promotion.DiagramTest (pTyped)
open RelativeGluing (specialize)
def introduce := useTests (constructorOp 0)
theorem introduceTyped (Γ : Env) : Judges Γ introduce
    (construct TT.Form.I Promotion.DiagramTest.P RelativeGluing.rezkCode GluingHorn.segalCode
      GlueLift.chosenLine ProductLine.low 0) := by
  have a := ((specialize constructorOpChecked Γ).app (.basic .interval)).app (pTyped Γ)
  have b := ((a.app (Categories.rezkTyped Γ)).app (Realization.codeTyped Γ)).app
    (Categories.liftsTyped Γ)
  exact b.app (ProductLine.lowTyped Γ)

def inputOp (n : Nat) := Expr.two .app (evaluate (useTests (assemble n 0)) Categories.square introduce) (cutFamily n)

theorem inputTyped (Γ : Env) (n : Nat) (hn : n ≤ 1) :
    Judges Γ (inputOp n) (arrows n (input (.var 3) (.var 2) (.var 1) (.var 0))) := by
  have k : Every .empty (assemble n 0) (assembleRule n 0) := by
    have e : n = 0 ∨ n = 1 := by omega
    rcases e with rfl|rfl
    · exact assembleTyped0
    · exact assembleTyped1
  have a := ((specialize k Γ).app (.basic .interval)).app (pTyped Γ)
  have b := ((a.app (Categories.rezkTyped Γ)).app (Realization.codeTyped Γ)).app
    (Categories.liftsTyped Γ)
  have t := (b.app (ProductLine.lowTyped Γ)).app (Categories.squareTyped Γ)
  have m : Judges Γ (inputOp n) (admissible n TT.Form.I Promotion.DiagramTest.P
      RelativeGluing.rezkCode GluingHorn.segalCode GlueLift.chosenLine ProductLine.low squareCode 0) :=
    (t.app (introduceTyped Γ)).app (cutFamilyTyped Γ n hn)
  exact m

theorem sub_dataOf (s : Sub) (x a : Expr) : sub s (Categories.dataOf x a) =
    Categories.dataOf (sub s x) (sub s a) := by
  simp only [Categories.dataOf,Categories.diagrams,Categories.pointRezk,Categories.inner,
    Categories.coherent,Products.sub_pairOf,Transpose.tested,Display.sub_sections,
    Transpose.sub_cubes,Transpose.sub_act,constSub _ (Categories.rezkTyped .empty),
    constSub _ (Categories.squareTyped .empty),constSub _ (Categories.liftsTyped .empty)]

theorem fromTests {Γ : Env} {n : Nat} {x a b f u v h : Expr}
    (hn : n ≤ 1) (hx : Judges Γ x (.univ n)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hf : Judges Γ f (Map x a b))
    (hu : Judges Γ u (Categories.dataOf x a)) (hv : Judges Γ v (Categories.dataOf x b))
    (hh : Judges Γ h (GlueLift.Preserves x a b f)) :
    ∃ k, Judges Γ k (valid x a b f) := by
  have z := applyGraph (inputTyped Γ n hn) hx ha hb hf
  rw [input,sub_fn,sub_fn,sub_fn,sub_dataOf,sub_dataOf,valid,sub_ready,
    constSub _ (dataTyped .empty),sub,sub,sub,sub,atBase,GlueLift.atSource,
    atTarget,GlueLift.atMap] at z
  exact ⟨_,((z.applyFn hu).applyFn hv).applyFn hh⟩

end LineInduction
end RSTT.FlatParameters.Derivation
