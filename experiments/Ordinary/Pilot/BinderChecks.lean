import Pilot.Binders
import Pilot.Dependent

/-!
Exercise the derived congruence rules with different argument syntax.
The last example distinguishes a free variable from a bound one after
substitution into a lambda.
-/
open RSTT RSTT.Simplicial
namespace Pilot.Example

def equalArgs : D base Ψ (.eq (.var 1) argument (F s)) :=
  .eta (cover (B := base) valid hs) (.var wfΨ 1)

/-- The right pair has been converted to the fiber of the left argument. -/
def equalApps : D base Ψ (.eq (.app (.var 0) (.var 1)) applied
    (.sigma (G s (.var 1)) (H s (.var 2) (.var 0)))) :=
  D.appCongr (.refl fn) equalArgs

def convertedApp : D base Ψ (.tm applied (.sigma (G s (.var 1)) (H s (.var 2) (.var 0)))) :=
  equalApps.regular.out.2.2

def equalSeconds : D base Ψ (.eq (.snd (.app (.var 0) (.var 1))) (.snd applied)
    (H s (.var 1) (.fst (.app (.var 0) (.var 1))))) :=
  equalApps.sndCongr

def firstComputation : D base Θ (.eq (.fst (.pair tag (.refl tag))) tag (F s)) :=
  let w := D.snoc target (target.lookup 0)
  .fstBeta (target.lookup 0) (.pathF (w.lookup 0) (.var w 0) (.var w 0)) tagged (.introId tagged)

def secondComputation :
    D base Θ (.eq (.snd (.pair tag (.refl tag))) (.refl tag) (G s tag)) :=
  let w := D.snoc target (target.lookup 0)
  D.sndBetaOf (.pathF (w.lookup 0) (.var w 0) (.var w 0)) tagged (.introId tagged)

theorem distinctFibers :
    (G s (.fst (.pair tag (.refl tag)))) ≠ G s tag := by
  intro h
  cases h

/-- Γ = (w : F(s)). The old variable w occurs at index 1 in the body. -/
def capture : D base Θ (.tm (.lam (.pair (.var 1) (.var 0)))
    (.pi (G s (.var 0)) (.sigma (F s) (G s (.var 0))))) :=
  let a := target.lookup 0
  let g := D.pathF a (.var target 0) (.var target 0)
  let z := D.snoc target g
  let y := D.snoc z (z.lookup 1)
  .lam g (.pair (z.lookup 1) (.pathF (y.lookup 0) (.var y 0) (.var y 0))
    (.var z 1) (.var z 0))

def replaceW : Fits base Θ Θ (fun _ => tag) where
  target := target
  vars i := by
    cases i using Fin.cases with
    | zero => exact tagged
    | succ i => exact Fin.elim0 i

def noCapture : D base Θ (.tm (.lam (.pair (paint s (.var 1)) (.var 0)))
    (.pi (G s tag) (.sigma (F s) (G s (.var 0))))) :=
  capture.replace replaceW

/-- Instantiating the function variable changes the term under the
dependent second projection as well as the function application. -/
def closedOverW : D base Θ
    (.ty (H s tag (.fst (.app (sectionTm t) tag)))) :=
  secondFormation.replace (.one target (sectionTyped ht target))

end Pilot.Example
