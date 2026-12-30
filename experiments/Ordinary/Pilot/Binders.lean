import Pilot.Faces

/-!
Binder regression. Both F(u) and its displayed fibers change literally
on specialization. G and H also depend on the bound ordinary variables.
-/
open RSTT RSTT.Simplicial
namespace Pilot.Example

variable {n m : Nat} {B : Base n} {Γ : Ctx n m} {p : Point sig n}

/-- Π (x : F(p)), Σ (y : G(p,x)), H(p,x,y). -/
def nested (p : Point sig n) : Ty n m :=
  .pi (F p) (.sigma (G p (.var 0)) (H p (.var 1) (.var 0)))

def sectionTm (p : Point sig n) : Tm n m :=
  .lam (.pair (.refl (.var 0)) (paint p (.refl (.refl (.var 0)))))

def sectionTyped (hp : Typed B.cube p interval) (w : D B Γ .ctx) :
    D B Γ (.tm (sectionTm p) (nested p)) :=
  let a := formed hp w
  let x := D.snoc w a
  let g := D.pathF (x.lookup 0) (.var x 0) (.var x 0)
  let y := D.snoc x g
  let h := D.pathF (y.lookup 0) (.var y 0) (.var y 0)
  let r := D.introId (.var x 0)
  .lam a (.pair g h r (painted hp x (.pathF g r r) (.introId r)))

def genericSection : D (base.up interval) .nil (.tm (sectionTm u) (nested u)) :=
  sectionTyped hu (.nil (MapB.weaken (B := base) valid interval).wf)

def binderComparison : D base .nil (.te (nested s) (nested t)) :=
  genericSection.regular.out.compareTy hs ht same

/-- Invert the equality on the right. Its inner codomain is now over
x : F(t), y : G(t,x). -/
def rightInner : D base ((Ctx.nil.snoc (F t)).snoc (G t (.var 0)))
    (.ty (H t (.var 1) (.var 0))) :=
  binderComparison.regular.out.2.openPi.2.openSigma.2

def sectionEq : D base .nil (.eq (sectionTm s) (sectionTm t) (nested s)) :=
  D.point hs ht same genericSection

def onLeft : D base .nil (.tm (sectionTm t) (nested s)) :=
  sectionEq.regular.out.2.2

theorem changedBinders :
    (F s : Ty 2 0) ≠ F t ∧ (G s (.var 0) : Ty 2 1) ≠ G t (.var 0) ∧
    (H s (.var 1) (.var 0) : Ty 2 2) ≠ H t (.var 1) (.var 0) ∧
    (sectionTm s : Tm 2 0) ≠ sectionTm t := by
  repeat' first | constructor | intro h; cases h

/-- Use a function *variable* at a converted type. Neither beta reduction
nor inversion of a lambda introduction could establish the result. -/
def Ψ : Ctx 2 2 := Θ.snoc (nested t)
def wfΨ : D base Ψ .ctx :=
  .snoc target (binderComparison.regular.out.2.prepend target)

def fn : D base Ψ (.tm (.var 0) (nested s)) :=
  .conv (.var wfΨ 0) (.tySym ((binderComparison.prepend target).weaken wfΨ))

def argument : Tm 2 2 := paint s (.var 1)
def arg : D base Ψ (.tm argument (F s)) := tagged.weaken wfΨ

def applied : Tm 2 2 := .app (.var 0) argument
def fiber : Ty 2 2 := .sigma (G s argument) (H s (paint s (.var 2)) (.var 0))

def application : D base Ψ (.tm applied fiber) := .app fn arg
def resultFormation : D base Ψ (.ty fiber) := application.regular.out
def secondFormation : D base Ψ (.ty (H s argument (.fst applied))) :=
  (D.snd application).regular.out

def etaFn : D base Ψ (.tm (.lam (.app (.var 1) (.var 0))) (nested s)) :=
  (D.piEta fn).regular.out.2.2
def etaPair : D base Ψ (.tm (.pair (.fst applied) (.snd applied)) fiber) :=
  (D.sigmaEta application).regular.out.2.2

/-- β with a non-variable argument inside the family of a dependent pair. -/
def computation : D base Θ (.eq (.app (sectionTm s) tag)
    (.pair (.refl tag) (paint s (.refl (.refl tag))))
    (.sigma (G s tag) (H s (paint s (.var 1)) (.var 0)))) := by
  let x := D.snoc target (formed hs target)
  let g := D.pathF (x.lookup 0) (.var x 0) (.var x 0)
  let y := D.snoc x g
  let h := D.pathF (y.lookup 0) (.var y 0) (.var y 0)
  let r := D.introId (.var x 0)
  exact .piBeta (formed hs target)
    (.pair g h r (painted hs x (.pathF g r r) (.introId r))) tagged

end Pilot.Example
