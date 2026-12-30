import Foundation

open RSTT

namespace Tests.Structural
open RSTT.Simplicial

variable {n : Nat} {Ξ : CubeCtx sig n} {x y z : Point sig n}

-- The two branches cite different occurrences of x ≤ y under their fresh
-- assumption. The first branch also uses a rule with two premises.
private def branches (hx : Typed Ξ x interval) (hy : Typed Ξ y interval)
    (hz : Typed Ξ z interval) :
    Deriv theory Ξ [le x y, le x y] (.disj (le x z) (.conj (le x y) (le z y))) :=
  let hp := leForm hx hy
  .casesOr (leTotal hy hz)
    (.inl (leTrans (.hyp (.there .here) hp) (.hyp .here (leForm hy hz)))
      (.conj hp (leForm hz hy)))
    (.inr (leForm hx hz)
      (.conj (.hyp (.there (.there .here)) hp) (.hyp .here (leForm hz hy))))

-- Replace both occurrences by the projection of an ambient conjunction.
example (hx : Typed Ξ x interval) (hy : Typed Ξ y interval) (hz : Typed Ξ z interval) :
    Deriv theory Ξ [.conj (le x y) .top] (.disj (le x z) (.conj (le x y) (le z y))) :=
  let d := (branches hx hy hz).contract
  Deriv.cut (.left (.hyp .here (.conj (leForm hx hy) .top)))
    (d.weaken (.conj (le x y) .top)).exchange

-- Repeat at the sequent level, then substitute points from another context.
example {m : Nat} {Υ : CubeCtx sig m} {σ : PSub sig n m}
    (hx : Typed Ξ x interval) (hy : Typed Ξ y interval) (hz : Typed Ξ z interval)
    (h : TypedSub Ξ Υ σ) :
    Entails theory Υ [.conj (le (x.subst σ) (y.subst σ)) .top]
      (.disj (le (x.subst σ) (z.subst σ))
        (.conj (le (x.subst σ) (y.subst σ)) (le (z.subst σ) (y.subst σ)))) := by
  have hp := leForm hx hy
  have d : Entails theory Ξ [le x y, le x y] (.disj (le x z) (.conj (le x y) (le z y))) :=
    ⟨⟨(WF.single hp).cons hp, branches hx hy hz⟩⟩
  have hc : Form Ξ (.conj (le x y) .top) := .conj hp .top
  have a : Entails theory Ξ [.conj (le x y) .top] (le x y) :=
    ⟨⟨WF.single hc, .left (.hyp .here hc)⟩⟩
  exact (a.cut (d.contract.weaken hc).exchange).subst h

-- Only the newest of two identical hypotheses is cut. Check the proof tree,
-- since the conclusion alone cannot distinguish these occurrences.
example :
    let d : Deriv theory Ξ [.top] .top := .truth
    let e : Deriv theory Ξ [.top, .top] (.conj .top .top) :=
      .conj (.hyp .here .top) (.hyp (.there .here) .top)
    d.cut e = Deriv.conj .truth (.hyp .here .top) := rfl

-- The motive u ≤ x mentions both the fresh point and an old variable.
-- Replace x by the second projection of a product variable.
private def viaMotive : Deriv theory (CubeCtx.single interval) []
    (le (.fst (.pair zero one)) (.var 0)) :=
  Deriv.substEq (T := theory) (Ξ := CubeCtx.single interval) (Φ := [])
    (p := le (.var 0) (.var 1))
    typedZero (.fst (.pair typedZero typedOne)) (.symm (.betaFst typedZero typedOne))
    (leForm (.var 0) (.var 1)) (lower (.var 0))

example : Deriv theory (CubeCtx.single (.prod .unit interval)) []
    (le (.fst (.pair zero one)) (.snd (.var 0))) := by
  have hx : Typed (CubeCtx.single (.prod .unit interval)) (.snd (.var 0)) interval :=
    .snd (.var 0)
  exact viaMotive.subst (TypedSub.singleton hx)

-- Exchange crosses distinct sorts, while contraction identifies like sorts.
example : Deriv theory (((intervalCtx 0).push interval).push .unit) []
    (.eq (.snd (.pair (.var 0) (.var 1))) (.var 1)) :=
  let d : Deriv theory (((intervalCtx 0).push .unit).push interval) []
      (.eq (.snd (.pair (.var 1) (.var 0))) (.var 0)) := .betaSnd (.var 1) (.var 0)
  d.exchangePoints

example : Deriv theory ((intervalCtx 0).push interval)
    [le (.var 0) (.var 0)] (le (.var 0) (.var 0)) :=
  let d : Deriv theory (((intervalCtx 0).push interval).push interval)
      [le (.var 1) (.var 0)] (le (.var 1) (.var 0)) :=
    .hyp .here (leForm (.var 1) (.var 0))
  d.contractPoints

-- Figure 2 gives a projection equation as a tope on distinct raw points.
example : Point.fst (Point.pair (zero : Point sig 0) one) ≠ zero := by
  intro h
  cases h

example : Entails theory (intervalCtx 0) [] (.eq (.fst (.pair zero one)) zero) :=
  ⟨⟨WF.nil, .betaFst typedZero typedOne⟩⟩

-- An interval point cannot be projected as a product.
example (I : Cube sig) : ¬ Typed Ξ (.fst zero) I := by
  intro h
  cases h with
  | fst p => cases p

end Tests.Structural
