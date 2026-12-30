import Tests.Ordinary.Simplicial

open RSTT RSTT.Simplicial RSTT.Ordinary

namespace Tests.Ordinary.Interval

/-!
Binder regression. Both F(u) and its displayed fibers change literally
on specialization. G and H also depend on the bound ordinary variables.
-/

variable {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m} {p : Point sig n}

/-- Π (x : F(p)), Σ (y : G(p,x)), H(p,x,y). -/
def nested (p : Point sig n) : Ty sig n m :=
  .pi (F p) (.sigma (G p (.var 0)) (H p (.var 1) (.var 0)))

def sectionTm (p : Point sig n) : Tm sig n m :=
  .lam (.pair (.refl (.var 0)) (paint p (.refl (.refl (.var 0)))))

def sectionTyped (hp : Typed B.cube p interval) (w : Derivation B Γ .ctx) :
    Derivation B Γ (.tm (sectionTm p) (nested p)) :=
  let a := formed hp w
  let x := Derivation.snoc w a
  let g := Derivation.pathF (x.lookup 0) (.var x 0) (.var x 0)
  let y := Derivation.snoc x g
  let h := Derivation.pathF (y.lookup 0) (.var y 0) (.var y 0)
  let r := Derivation.introId (.var x 0)
  .lam a (.pair g h r (painted hp x (.pathF g r r) (.introId r)))

def genericSection : Derivation (base.up interval) .nil (.tm (sectionTm u) (nested u)) :=
  sectionTyped hu (.nil (BaseMap.weaken (B := base) valid interval).wf)

def binderComparison : Derivation base .nil (.te (nested s) (nested t)) :=
  genericSection.regular.out.compareTy hs ht same

/-- Invert the equality on the right. Its inner codomain is now over
x : F(t), y : G(t,x). -/
def rightInner : Derivation base ((Ctx.nil.snoc (F t)).snoc (G t (.var 0)))
    (.ty (H t (.var 1) (.var 0))) :=
  binderComparison.regular.out.2.openPi.2.openSigma.2

def sectionEq : Derivation base .nil (.eq (sectionTm s) (sectionTm t) (nested s)) :=
  Derivation.point hs ht same genericSection

def onLeft : Derivation base .nil (.tm (sectionTm t) (nested s)) :=
  sectionEq.regular.out.2.2

theorem changedBinders :
    (F s : Ty sig 2 0) ≠ F t ∧ (G s (.var 0) : Ty sig 2 1) ≠ G t (.var 0) ∧
    (H s (.var 1) (.var 0) : Ty sig 2 2) ≠ H t (.var 1) (.var 0) ∧
    (sectionTm s : Tm sig 2 0) ≠ sectionTm t := by
  repeat' first | constructor | intro h; cases h

/-- Use a function *variable* at a converted type. Neither beta reduction
nor inversion of a lambda introduction could establish the result. -/
def Ψ : Ctx sig 2 2 := Θ.snoc (nested t)
def wfΨ : Derivation base Ψ .ctx :=
  .snoc target (binderComparison.regular.out.2.prepend target)

def fn : Derivation base Ψ (.tm (.var 0) (nested s)) :=
  .conv (.var wfΨ 0) (.tySym ((binderComparison.prepend target).weaken wfΨ))

def argument : Tm sig 2 2 := paint s (.var 1)
def arg : Derivation base Ψ (.tm argument (F s)) := tagged.weaken wfΨ

def applied : Tm sig 2 2 := .app (.var 0) argument
def fiber : Ty sig 2 2 := .sigma (G s argument) (H s (paint s (.var 2)) (.var 0))

def application : Derivation base Ψ (.tm applied fiber) := .app fn arg
def resultFormation : Derivation base Ψ (.ty fiber) := application.regular.out
def secondFormation : Derivation base Ψ (.ty (H s argument (.fst applied))) :=
  (Derivation.snd application).regular.out

def etaFn : Derivation base Ψ (.tm (.lam (.app (.var 1) (.var 0))) (nested s)) :=
  (Derivation.piEta fn).regular.out.2.2
def etaPair : Derivation base Ψ (.tm (.pair (.fst applied) (.snd applied)) fiber) :=
  (Derivation.sigmaEta application).regular.out.2.2

/-- β with a non-variable argument inside the family of a dependent pair. -/
def computation : Derivation base Θ (.eq (.app (sectionTm s) tag)
    (.pair (.refl tag) (paint s (.refl (.refl tag))))
    (.sigma (G s tag) (H s (paint s (.var 1)) (.var 0)))) := by
  let x := Derivation.snoc target (formed hs target)
  let g := Derivation.pathF (x.lookup 0) (.var x 0) (.var x 0)
  let y := Derivation.snoc x g
  let h := Derivation.pathF (y.lookup 0) (.var y 0) (.var y 0)
  let r := Derivation.introId (.var x 0)
  exact .piBeta (formed hs target)
    (.pair g h r (painted hs x (.pathF g r r) (.introId r))) tagged

/-!
Exercise the derived congruence rules with different argument syntax.
The last example distinguishes a free variable from a bound one after
substitution into a lambda.
-/

def equalArgs : Derivation base Ψ (.eq (.var 1) argument (F s)) :=
  .eta (cover (B := base) valid hs) (.var wfΨ 1)

/-- The right pair has been converted to the fiber of the left argument. -/
def equalApps : Derivation base Ψ (.eq (.app (.var 0) (.var 1)) applied
    (.sigma (G s (.var 1)) (H s (.var 2) (.var 0)))) :=
  Derivation.appCongr (.refl fn) equalArgs

def convertedApp : Derivation base Ψ (.tm applied (.sigma (G s (.var 1)) (H s (.var 2) (.var 0)))) :=
  equalApps.regular.out.2.2

def equalSeconds : Derivation base Ψ (.eq (.snd (.app (.var 0) (.var 1))) (.snd applied)
    (H s (.var 1) (.fst (.app (.var 0) (.var 1))))) :=
  equalApps.sndCongr

def firstComputation : Derivation base Θ (.eq (.fst (.pair tag (.refl tag))) tag (F s)) :=
  let w := Derivation.snoc target (target.lookup 0)
  .fstBeta (target.lookup 0) (.pathF (w.lookup 0) (.var w 0) (.var w 0)) tagged (.introId tagged)

def secondComputation :
    Derivation base Θ (.eq (.snd (.pair tag (.refl tag))) (.refl tag) (G s tag)) :=
  let w := Derivation.snoc target (target.lookup 0)
  Derivation.sndBetaOf (.pathF (w.lookup 0) (.var w 0) (.var w 0)) tagged (.introId tagged)

theorem distinctFibers :
    (G s (.fst (.pair tag (.refl tag)))) ≠ G s tag := by
  intro h
  cases h

/-- Γ = (w : F(s)). The old variable w occurs at index 1 in the body. -/
def capture : Derivation base Θ (.tm (.lam (.pair (.var 1) (.var 0)))
    (.pi (G s (.var 0)) (.sigma (F s) (G s (.var 0))))) :=
  let a := target.lookup 0
  let g := Derivation.pathF a (.var target 0) (.var target 0)
  let z := Derivation.snoc target g
  let y := Derivation.snoc z (z.lookup 1)
  .lam g (.pair (z.lookup 1) (.pathF (y.lookup 0) (.var y 0) (.var y 0))
    (.var z 1) (.var z 0))

def replaceW : TypedSubst base Θ Θ (fun _ => tag) where
  target := target
  vars i := by
    cases i using Fin.cases with
    | zero => exact tagged
    | succ i => exact Fin.elim0 i

def noCapture : Derivation base Θ (.tm (.lam (.pair (paint s (.var 1)) (.var 0)))
    (.pi (G s tag) (.sigma (F s) (G s (.var 0))))) :=
  capture.replace replaceW

/-- Instantiating the function variable changes the term under the
dependent second projection as well as the function application. -/
def closedOverW : Derivation base Θ
    (.ty (H s tag (.fst (.app (sectionTm t) tag)))) :=
  secondFormation.replace (.one target (sectionTyped ht target))

end Tests.Ordinary.Interval
