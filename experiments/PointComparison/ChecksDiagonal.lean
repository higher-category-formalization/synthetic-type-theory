import PointComparison.Diagonal
import Foundation.RSTT.Simplicial.Interval
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- The proposed single test judgment Z, entirely within A. -/
namespace RSTT.Displayed.ZeroTest

open Simplicial

def face : Shape interval := ⟨.eq (.var 0) zero, .eq (.var 0) typedZero⟩
def ambient : Base theory 1 := ⟨intervalCtx 1, [.eq (.var 0) zero]⟩

def Z : Type := TmEq ambient (slot face .unit)
    (.eval (.var 0) (.var 0)) (.eval (.var 0) zero) .unit

def instanceZ (h : One theory face) : Z := by
  have p : Holds ambient (.eq (.var 0) zero) :=
    bySlot (.single (.eq (.var 0) typedZero)) .here
  exact h.apply (B := ambient) (F := .unit) (s := .var 0) (t := zero)
    (.unitF (.nil (BaseMap.enter p.context face (B := ambient)).wf))
    (.var 0) typedZero p ⟨p.context, .refl typedZero⟩ p (.tyRefl (.unitF (.nil p.context)))

theorem obstruction (failure : ¬ Nonempty Z) : ¬ Nonempty (On theory face) :=
  fun ⟨h⟩ => failure ⟨instanceZ h.one⟩

end RSTT.Displayed.ZeroTest

open Lean

run_cmd do
  let env ← getEnv
  for n in [`RSTT.Ordinary.Derivation, `RSTT.Absolute.Derivation,
      `RSTT.Evaluation.Derivation, `RSTT.Variable.Derivation,
      `RSTT.Displayed.Derivation.pointOn, `RSTT.Displayed.Derivation.evalPoint,
      `RSTT.Displayed.Derivation.evalVar] do
    if env.contains n then throwError "Unexpected import or rule {n}"
  for n in [`RSTT.Displayed.Derivation.point, `RSTT.Displayed.Derivation.star,
      `RSTT.Displayed.Diagonal.specialize, `RSTT.Displayed.On.generic,
      `RSTT.Displayed.Generic.one, `RSTT.Displayed.One.closed, `RSTT.Displayed.One.onShape,
      `RSTT.Displayed.all_iff_generic, `RSTT.Displayed.Generic.compareType,
      `RSTT.Displayed.ZeroTest.obstruction,
      `RSTT.Displayed.on_iff_one, `RSTT.Displayed.one_iff_generic, `RSTT.Displayed.on_iff_generic] do
    unless env.contains n do throwError "Missing declaration {n}"
    for a in ← collectAxioms n do
      unless a == ``propext || a == ``Quot.sound do
        throwError "Unexpected axiom {a} for {n}"
  logInfo m!"Displayed A only. Annotated J present: {env.contains `RSTT.Displayed.Derivation.idElim}"

#print axioms RSTT.Displayed.On.generic
#print axioms RSTT.Displayed.Generic.one
#print axioms RSTT.Displayed.One.onShape
#print axioms RSTT.Displayed.on_iff_generic
#print axioms RSTT.Displayed.all_iff_generic
#print axioms RSTT.Displayed.Generic.compareType
#print axioms RSTT.Displayed.ZeroTest.obstruction
