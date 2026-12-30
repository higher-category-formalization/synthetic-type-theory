import FlatParameters.PromotionRaw
import FlatParameters.FlatInputs

/-! Check the open expression for the actual normalized side, retaining the term itself under substitution. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Corners.Trace
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5200000

namespace Rows

open Transpose (add)

def sideOn :=
  let a := free 0
  let b := free 1
  let e := free 2
  let m := free 3
  let n := free 4
  let v := free 5
  let l := free 6
  let k := free 7
  let d := free 8
  let t := free 9
  Geometry.canonical a b d v (move a b e m n l k d t) 10
def specOn :=
  let a := free 0
  let b := free 1
  let d := free 8
  arr (two d b b) (edge a (bottom a b d)) 10

def entries :=
  let a := free 0
  let b := free 1
  let e := free 2
  let m := free 3
  let n := free 4
  [across a b e (free 8) 9, domain a 8, toPoint a e m n 7, fromPoint a b m n 6,
    lowerBound a b m 5, op a 4, op a 3, a 2, a 1, U 0 0]

def scope := entries.foldr (fun x s => Scope.bind s x) Scope.empty

theorem sideOpen : Every scope.env sideOn specOn := by
  have h := ((check (colimits 100) scope (embed sideOn) specOn).get (by decide +kernel)).down
  rw [raw_embed] at h
  exact h

theorem sideJudge : Judges scope.env sideOn specOn := by
  have h : Rises 0 scope.env scope.env := by
    iterate 10 apply Rises.snoc
    exact Rises.empty 0 _
  exact sideOpen h

def args :=
  let base : Sub := fun _ => .univ 0
  let f := add (add (add base (I 0)) (lo 0)) (hi 0)
  let w := add (add (add f (meet 0)) (join 0)) (low 0)
  add (add (add (add w (starts 0)) (stops 0)) (D 2)) Input.t

theorem assignment (Γ : Env) : SubOK scope.env (Input.stage Γ) args := by
  let Δ := Input.stage Γ
  have d : Judges Δ (D 2) Input.d := (Judges.here (Γ:=Γ) (a:=Input.d)).wk Input.h
  unfold scope entries args
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (Input.selectTyped Γ))
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact d)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (stopsTyped Δ))
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (startsTyped Δ))
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (.basic .botLe))
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (.basic .join))
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (.basic .meet))
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (.basic .hi))
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (.basic .lo))
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (.basic .interval))
  intro k a ρ z
  cases z.1

def chosenSide := Geometry.canonical I lo D low (normalized D (select D H))
theorem sideTyped (Γ : Env) :
    Judges (Input.stage Γ) (chosenSide 2) (arr (two D lo lo) (TT.dsections A) 2) :=
  sideJudge.replace (assignment Γ)

end Rows
end RSTT.FlatParameters.Derivation.Promotion.Corners.Trace
