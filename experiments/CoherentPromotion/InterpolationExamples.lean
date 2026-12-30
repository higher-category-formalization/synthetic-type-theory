import FlatParameters.PromotionRowEquality

/-! Spell out both endpoints and the values to check at the off-diagonal vertex. -/

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT.Form TT.Induction Disjunction Horn Promotion Promotion.Geometry Promotion.Interpolation
set_option maxRecDepth 32000
set_option maxHeartbeats 6300000

namespace InterpolationExamples

def statement := all (domain I) fun d =>
  let data := all I fun i => all I fun j => all I fun s =>
    arr (le j s) (arr (le s i) (two d i j))
  all data fun u =>
    let left := lam I fun i => lam I fun j => lam (le j i) fun p =>
      five u i j j (app same j) p
    let right := lam I fun i => lam I fun j => lam (le j i) fun p =>
      five u i j i p (app same i)
    arr (detection I lo hi meet d) (all (two d hi lo) fun x =>
      arr (all I fun s => eq (five u hi lo s (app low s) (app high s)) x)
        (eq left right))

example (Γ : Env) : Judges Γ actual (statement 0) := pathTyped Γ

def rowProof :=
  evaluate (evaluate (evaluate (evaluate (evaluate rowsOp (I 0) (lo 0)) (hi 0) (meet 0))
    (join 0) (same 0)) (.basic .joinAbsorb) (.basic .intervalSet)) (starts 0) (stops 0)

def rowType := all (domain I) fun d => all (across I lo hi d) fun t =>
  arr (constants I d t) (all I fun j => all I fun i => all (two d i j) fun x =>
    eq (five (onRows I lo hi meet join starts stops d t) j i i (app same i) x) x)

example (Γ : Env) : Judges Γ rowProof (rowType 0) := by
  have v : Judges Γ rowsOp (finalType 0) := rowsReady.closed 0 Γ
  have h := (((v.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .meet)
  have p := (((h.app (.basic .join)).app (.basic .leSelf)).app (.basic .joinAbsorb)).app
    (.basic .intervalSet)
  exact (p.app (startsTyped Γ)).app (stopsTyped Γ)

end InterpolationExamples
