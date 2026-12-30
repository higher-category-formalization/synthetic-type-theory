import FlatParameters.Glue36Cases
import FlatParameters.TotalApply

/-! From two endpoint tests to an arbitrary pair whose second coordinate comes from a parameter type. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT Script
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace A4.Test
def pairOf (a i : Script) := sig a fun _ => i
def casesOn (i b e t r : Script) :=
  piT (arr i (U 0)) fun d => arr (app d b) (arr (app d e) (piT t fun y => app d (app r y)))
def maps (s a b : Script) := piT s fun z => arr (app a z) (app b z)
def test (a b f z : Script) := eqv (app a z) (app b z) (app f z)
def endAt (x i a b f j : Script) := piT x fun u => test a b f (pair (pairOf x i) u j)
def cell (a b f t r z : Script) :=
  piT t fun y => arr (Script.path (app r y) (snd z)) (test a b f z)
def setup (n : Nat) (k : Script → (Script → Script) → Script)
    (d : Script → Script → Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script → Script) :=
  k (U 0) fun i => k i fun l => k i fun h => k (U 0) fun t =>
  k (arr t i) fun r => k (casesOn i l h t r) fun choose => k (U n) fun x =>
  let s := pairOf x i
  k (arr s (U 0)) fun a => k (arr s (U 0)) fun b => k (maps s a b) fun f =>
  k (endAt x i a b f l) fun u => k (endAt x i a b f h) fun v =>
  k s (d i l h t r choose x a b f u v)

def rule (n : Nat) := setup n piT fun _ _ _ t r _ _ a b f _ _ z => cell a b f t r z
def body (n : Nat) := setup n lam fun i _ _ t r choose x a b f u v z =>
  let s := pairOf x i
  let k := lam x fun y => lam i fun j =>
    lam t fun w => lam (Script.path (app r w) j) fun p =>
      let d := lam i fun c => test a b f (pair s y c)
      let base := app (app (app (app choose d) (app u y)) (app v y)) w
      elim 0 i (app r w) (lam i fun c => lam (Script.path (app r w) c) fun _ => app d c) base j p
  split z (lam s (cell a b f t r)) k
theorem small : Every .empty (body 0).read (rule 0).read :=
  verified (t:=body 0) (a:=rule 0) 140 (by unfold derivable; decide +kernel)
theorem large : Every .empty (body 1).read (rule 1).read :=
  verified (t:=body 1) (a:=rule 1) 140 (by unfold derivable; decide +kernel)
theorem typed (Γ : Env) (n : Nat) (hn : n ≤ 1) : Judges Γ (body n).read (rule n).read := by
  have e : n = 0 ∨ n = 1 := by omega
  rcases e with rfl | rfl
  · exact small.closed 0 Γ
  · exact large.closed 0 Γ

end A4.Test

end RSTT.FlatParameters.Derivation.Glue36
