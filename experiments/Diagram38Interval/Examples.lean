import FlatParameters.Diagram38Interval
import FlatParameters.Diagram38

open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT LICS.Mode
open Diagram38.Interval

namespace IntervalExample

example (Γ : Env) : Judges Γ (lineEquivalence TT.cat)
    (equivType (Diagram38.input X) TT.cat.power) :=
  lineEquivalenceTyped (Categories.categoryTyped Γ)

example (Γ : Env) : Judges Γ (pointEquivalence TT.cat)
    (equivType (X.fn TT.cat) TT.cat) :=
  pointEquivalenceTyped (Categories.categoryTyped Γ)

example (Γ : Env) :
    ∃ h, Judges Γ h (FlatParameters.invertible (.one .flat TT.cat.power)
      (.one .flat (Diagram38.input X)) (.one .mapFlat (project TT.cat))) := by
  have y := Categories.categoryTyped (Γ.lock flat)
  have p := projectTyped y
  have e := evaluateTyped y
  have a := arrowsTyped y
  have b := linesTyped y
  have l := FlatEquiv.liftTyped a e p (lineRightTyped y)
  have r := FlatEquiv.liftTyped b p e (lineLeftTyped y)
  exact ⟨_,QuasiInverse.isEquivTyped (.flat a) (.flat b) (.mapFlat p) (.mapFlat e) l r⟩

example (f : Expr) :
    Conv (.two .app (atCenter TT.cat) (.two .app (slice TT.cat (.basic .lo)) f))
      (.two .app (.two .app (Diagram38.Interval.evaluate TT.cat) f) (.basic .lo)) :=
  evaluateSlice _ _ _

example (g : Expr) :
    Conv (.two .app (slice TT.cat (.basic .hi)) (.two .app (project TT.cat) g))
      (.two .app (constant TT.cat) (.two .app g (.basic .hi))) :=
  projectSlice _ _ _

end IntervalExample
