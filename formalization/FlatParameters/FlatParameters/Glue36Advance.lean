import FlatParameters.Glue36Selected

/-! Build the endpoint-adjusted transport and its initial comparison in the open context. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open MarkedRows.Variables (valid checkOpen)
namespace Origin
open Relative.Lattice (comm bottomJoin topJoin)
def j := free 3
def c := free 4
def l := free 5
def r := free 6
def line := free 7
def v := free 8
def motion :=
  ([moves i b e line 8,arr i (U 0) 7,topJoin i e j 6,bottomJoin i b j 5,comm i j 4,
    Relative.Lattice.op i 3,i 2,i 1,U 0 0] : List Expr).foldr (fun y u => Scope.bind u y) Scope.empty
theorem moveReady : Every motion.env (along i b e j c l r line v 9) (shiftType i e line 9) :=
  checkOpen (σ:=motion) (by unfold valid; decide +kernel)
end Origin

namespace Open
open Transpose (add)
def basics := add (add (add (fun _ => .univ 0) (I 0)) (lo 0)) (hi 0)
def feed := add (add (add (add (add (add basics (.basic .join)) (.basic .joinComm))
  Relative.Lattice.joinB) Relative.Lattice.joinH) (curve 4)) (maps 4)

variable (Γ : Env) (n : Nat)

theorem shiftReady : Judges (point Γ n) (step 4) (shiftType I hi curve 4) := by
  let Δ := point Γ n
  have h : SubOK Origin.motion.env Δ feed := by
    unfold Origin.motion feed basics
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact movesReady Γ n)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact curveReady Γ n)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Relative.Lattice.joinHTyped Δ)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Relative.Lattice.joinBTyped Δ)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .joinComm)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .join)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .hi)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .lo)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .interval)
    intro i t ρ e
    cases e.1
  exact MarkedRows.fromOpen (σ:=Origin.motion) h Origin.moveReady

def accord := agreement x a w u
theorem accordReady : Judges (point Γ n) (accord 4) (compatible lo curve introLine step 4) := by
  have h := ((lowTyped (point Γ n)).app (curveReady Γ n)).app (movesReady Γ n)
  have v := ((shiftReady Γ n).app (.basic .lo)).wk (lower 4)
  have d := (mapReady Γ n).wk (lower 4)
  have h₀ := (curveReady Γ n).app (.basic .lo)
  have z := ((curveReady Γ n).app (.basic .hi)).wk (lower 4)
  have q : Judges (point Γ n) (compatible lo curve introLine step 4) (.univ 0) :=
    .pi h₀ (.ident z (d.app .here) (v.app .here))
  have p : Conv (two maps (idLine I) (free 4) 5) (app introLine (free 4) 5) :=
    ((conversion _ _ 60).get (by decide +kernel)).down
  exact h.conv q (.bind (.refl _) (.two p (.refl _)))

end Open

end RSTT.FlatParameters.Derivation.Glue36
