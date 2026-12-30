import Pilot

/-! Downstream checks for the ordinary-layer pilot. -/
open RSTT RSTT.Simplicial Pilot Pilot.Example

-- Specialize the general theorem while leaving one dependent slot.
-- This checks the nonempty-suffix conclusion separately from replaceEq.
def bodyLike (p : Point sig 2) : Tm 2 2 := paint p (.refl (.var 0))

def underZ : D base (Θ.snoc (H s tag (.refl tag)))
    (.eq (bodyLike s) (bodyLike t)
      (K s (paint s (.var 1)) (.refl (paint s (.var 1))) (.var 0))) := by
  let xy := (Ctx.nil.snoc (F s)).snoc (G s (.var 0))
  let h := Fits.tail (Γ := xy) (A := H s (.var 1) (.var 0)) assigned
  exact h.eqOver (.snoc .nil (H s (.var 1) (.var 0))) specialized

example : D base Θ (.ty result) := substitutedGlue.regular.out
example : D base Θ (.tm (output s) result) := again.regular.out.2.1
example : D base Θ (.tm (output t) result) := checkedRhs
example : D base (X t) (.tm (body s) (R t)) :=
  .conv (specialized.regular.out.2.1.changeCtx Pilot.Example.compare.symm.fit)
    ((generic.regular.out.compareTy hs ht same).changeCtx Pilot.Example.compare.symm.fit)

#print axioms D.rebase
#print axioms D.prepend
#print axioms Fits.eqOver
#print axioms D.replaceEq
#print axioms D.replace
#print axioms Over.fit
#print axioms D.compareTy
#print axioms D.compareCtx
#print axioms CtxEq.symm
#print axioms CtxEq.trans
#print axioms D.regular
#print axioms D.displayedLeft
#print axioms D.displayedRight
#print axioms D.fromBranch
#print axioms D.localEq
#print axioms different
#print axioms firstStep
#print axioms partialWF
#print axioms changed
#print axioms underZ
#print axioms checkedRhs
#print axioms again
#print axioms substitutedGlue
#print axioms coincident
#print axioms deadBranch
#print axioms converted

-- Use only ordinary typing as input for application and projection.
section
variable {n m : Nat} {B : Base n} {Γ : Ctx n m} {A : Ty n m} {P : Ty n (m+1)}
  {f a w : Tm n m}

example (d : D B Γ (.tm f (.pi A P))) (x : D B Γ (.tm a A)) :
    D B Γ (.ty (P.sub (Sub.one a))) := (D.app d x).regular.out

example (d : D B Γ (.tm w (.sigma A P))) :
    D B Γ (.ty (P.sub (Sub.one (.fst w)))) := (D.snd d).regular.out

example : D base Ψ (.ty (H s argument (.fst applied))) := secondFormation
example : D base Θ (.tm (.snd (.pair tag (.refl tag))) (G s tag)) :=
  secondComputation.regular.out.2.1
example : D base Θ (.tm (.pair (.refl tag) (paint s (.refl (.refl tag))))
    (.sigma (G s tag) (H s (paint s (.var 1)) (.var 0)))) := computation.regular.out.2.2
end

-- Compare two substitutions under a lambda, keeping the new index fixed.
def varyW : Related base Θ base Θ Tm.var (fun _ => tag) where
  faces := .id target
  left := (CtxEq.refl target).fit
  right := replaceW
  vars i := by
    cases i using Fin.cases with
    | zero => exact .eta (cover (B := base) valid hs) (.var target 0)
    | succ i => exact Fin.elim0 i

example : D base Θ (.eq (.lam (.pair (.var 1) (.var 0)))
    (.lam (.pair (paint s (.var 1)) (.var 0)))
    (.pi (G s (.var 0)) (.sigma (F s) (G s (.var 0))))) :=
  capture.termCongr varyW

-- Use (2.2) at a nested Π/Σ type, apply to a variable, then substitute
-- for that variable via (*). Recover the right typing by regularity.
def instantiatedSection :
    D base Θ (.tm (.app (sectionTm t) tag)
      (.sigma (G s tag) (H s (paint s (.var 1)) (.var 0)))) :=
  let e := D.appCongr (sectionEq.prepend target) (.refl (.var target 0))
  (e.replaceEq replaceW).regular.out.2.2

#print axioms Sub.lift_comp
#print axioms Ty.inst_sub
#print axioms Tm.inst_sub
#print axioms D.weaken
#print axioms Fits.lift
#print axioms D.changeDomain
#print axioms D.etaBody
#print axioms D.openPi
#print axioms D.openSigma
#print axioms Related.lift
#print axioms D.familyEquiv
#print axioms D.natural
#print axioms D.typeCongr
#print axioms D.termCongr
#print axioms D.fiberEq
#print axioms D.appCongr
#print axioms D.pairCongr
#print axioms D.sndCongr
#print axioms D.sndBetaOf
#print axioms binderComparison
#print axioms rightInner
#print axioms onLeft
#print axioms changedBinders
#print axioms resultFormation
#print axioms secondFormation
#print axioms etaFn
#print axioms etaPair
#print axioms computation
#print axioms convertedApp
#print axioms equalSeconds
#print axioms secondComputation
#print axioms distinctFibers
#print axioms noCapture
#print axioms closedOverW
#print axioms instantiatedSection
