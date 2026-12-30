import FlatParameters.EdgeInnerRestriction
import FlatParameters.EdgeInnerLocal

/-! Pass to the marked sections of the horn and then restrict to the remaining face. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition.Inner
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (orth rows slice)
open MarkDistribution (mark)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


open GluingHorn (total rim restr predProp cutAt flatAt factors orthogonal)

def restrictRule := faces all fun t h r d _ _ _ _ => arr (orthogonal t h d) (orthogonal t r d)
def restrictTerm := lam Matching.composite fun comp => lam sectionRule fun sec =>
  faces lam fun t h r d m n j l => lam (orthogonal t h d) fun v =>
    let k := four (four sec t h r d) m n j l
    let b := five comp (flatAt t d) (rim t h d) (rim t r d) (restr t h d) (forget t h r d j)
    two b v k
def restrictArgs := arr Matching.composite (arr sectionRule restrictRule)

def fixed (t q d z : Form) := lam t fun i => mark (app q i) (app d i) (app z i)
def fixRule := factors all fun t h q d =>
  all (rows t d) fun z => arr (predProp t h) (arr (contained t q h)
    (arr (orthogonal t h d) (orthogonal t h (fixed t q d z))))
def fixTerm := lam RelativeGluing.relativeSum fun lift => lam supportRule fun extend =>
  factors lam fun t h q d => lam (rows t d) fun z => lam (predProp t h) fun m =>
  lam (contained t q h) fun j => lam (orthogonal t h d) fun u =>
    let p := lam t fun i => lam (app d i) fun y => arr (app q i) (eq y (app z i))
    let e := lam (rows t d) fun v =>
      six extend t h q (lam t fun i => eq (app v i) (app z i)) m j
    app (six lift (total t h) t (lam (total t h) fst) d p u) e
def fixArgs := arr RelativeGluing.relativeSum (arr supportRule fixRule)

theorem restrictChecked : Every .empty (restrictTerm 0) (restrictArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def restrictOp := evaluate (restrictTerm 0) Factor.composite sectionOp
theorem restrictTyped (Γ : Env) : Judges Γ restrictOp (restrictRule 0) := by
  have u : Judges Γ (restrictTerm 0) (restrictArgs 0) := restrictChecked.closed 0 Γ
  exact (u.app (Matching.compositeReady Γ)).app (sectionTyped Γ)

theorem fixChecked : Every .empty (fixTerm 0) (fixArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def fixOp := evaluate (fixTerm 0) RelativeGluing.displayTotal supportOp
theorem fixTyped (Γ : Env) : Judges Γ fixOp (fixRule 0) := by
  have u : Judges Γ (fixTerm 0) (fixArgs 0) := fixChecked.closed 0 Γ
  exact (u.app (RelativeGluing.relativeSumTyped Γ)).app (supportTyped Γ)

end RSTT.FlatParameters.Derivation.EdgeComposition.Inner
