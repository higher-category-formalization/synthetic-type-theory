import FlatParameters.Glue36Advance
import FlatParameters.GluingEndpoints

/-! Check the map at a pair, and the target family at an arbitrary base element. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Open
open Transpose (add)
open Transport35 (vertical level)
def fiber := atPoint x a w u
def target := bundle x a w
def argument := add (add (add (add basics (curve 4)) (introLine 4)) (step 4)) (accord 4)
def left := level x a lo
def right := level x a hi
def input := free 3
def direction (j : Form) := app (level x a j) u
def tag := app α (fst input)
def output := glued (app left (fst input)) (app right (fst input)) tag (eq (snd input) lo)
def resultAt (p : Form) := arr (app a p) (app target p)
def motive := lam base resultAt
def total (Γ : Env) (n : Nat) := (context Γ n).bind (base 3)

variable (Γ : Env) (n : Nat)

theorem pairReady : Judges (point Γ n) (fiber 4) (range I lo hi curve introLine 4) := by
  let Δ := point Γ n
  have h : SubOK Origin.frame.env Δ argument := by
    unfold Origin.frame argument basics
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact accordReady Γ n)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact shiftReady Γ n)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact mapReady Γ n)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact curveReady Γ n)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .hi)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .lo)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .interval)
    intro i t ρ e
    cases e.1
  exact MarkedRows.fromOpen (σ:=Origin.frame) h Origin.ready

theorem leftReady : Judges (context Γ n) (left 3) (arr x (U 0) 3) :=
  .lam (xReady Γ n) (((aReady Γ n).wk (x 3)).app
    (.pack ((baseSorted Γ n).wk (x 3)) .here (.basic .lo)))
theorem rightReady : Judges (context Γ n) (right 3) (arr x (U 0) 3) :=
  .lam (xReady Γ n) (((aReady Γ n).wk (x 3)).app
    (.pack ((baseSorted Γ n).wk (x 3)) .here (.basic .hi)))

theorem αReady : Judges (context Γ n) (α 3) (familyMap x left right 3) := by
  have d := ((leftReady Γ n).wk (x 3)).app (uReady Γ n)
  have r := ((rightReady Γ n).wk (x 3)).app (uReady Γ n)
  exact (incomingReady Γ n).conv (.pi (xReady Γ n) (d.fn r))
    ((conversion _ _ 55).get (by decide +kernel)).down

theorem outputReady : Judges (total Γ n) (output 4) (.univ 0) := by
  have z : Judges (total Γ n) (input 4) (base 4) := .here
  have l := ((leftReady Γ n).wk (base 3)).app z.fst
  have r := ((rightReady Γ n).wk (base 3)).app z.fst
  have q := ((αReady Γ n).wk (base 3)).app z.fst
  exact FlatParameters.Directed.glueTyped l r q z.snd
theorem targetReady : Judges (context Γ n) (target 3) (arr base (U 0) 3) :=
  .lam (baseSorted Γ n) (outputReady Γ n)

theorem resultReady : Judges (total Γ n) (resultAt input 4) (.univ 0) := by
  have z : Judges (total Γ n) (input 4) (base 4) := .here
  exact (((aReady Γ n).wk (base 3)).app z).fn (((targetReady Γ n).wk (base 3)).app z)
theorem motiveReady : Judges (context Γ n) (motive 3) ((base 3).fn (.univ 0)) :=
  .lam (baseSorted Γ n) (resultReady Γ n)

end Open

end RSTT.FlatParameters.Derivation.Glue36
