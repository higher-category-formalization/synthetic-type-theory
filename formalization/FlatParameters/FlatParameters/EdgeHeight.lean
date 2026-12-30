import FlatParameters.EdgeLower
import FlatParameters.LimitPi
import FlatParameters.RelativeGlueReady

/-! If restriction is an equivalence on D, it is an equivalence
on M(W,D,t) for any fixed W. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

open RelativeGluing (sumRule)
def family (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun a => k (U 0) fun b => k (arr a b) fun j =>
  k (arrow b) fun d => k (rows b d) (body a b j d)
def diagonal (b d t w : Form) := lam b fun y =>
  mark w (app d y) (app t y)
def withMark (b r : Form) := all (arrow b) fun d => all (rows b d) fun t =>
  arr (app r d) (all (U 0) fun w => app r (diagonal b d t w))
def paths (b r : Form) := all (arrow b) fun d => arr (app r d)
  (all (rows b d) fun f => all (rows b d) fun g => app r (lam b fun y => eq (app f y) (app g y)))
def piRule (b r : Form) := all (U 0) fun i => all (arr i (arrow b)) fun d =>
  arr (all i fun u => app r (app d u)) (app r (lam b fun y => all i fun u => two d u y))

theorem pathsTyped (Γ : Env) : Judges Γ RelativeGluing.onPaths (atMaps paths 0) := by
  have s : Every .empty (atMaps paths 0) (.univ 1) :=
    validate (by unfold accepts; decide +kernel)
  exact (RelativeGluing.restrictions Γ).conv (s.closed 0 Γ) (by
    iterate 4 apply Conv.bind (.refl _)
    exact .bind (.symm .beta) (.bind (.refl _) (.bind (.refl _) (.symm .beta))))
theorem piTyped (Γ : Env) : Judges Γ Limits.combine (atMaps piRule 0) := by
  have s : Every .empty (atMaps piRule 0) (.univ 1) :=
    validate (by unfold accepts; decide +kernel)
  exact (Limits.combineTyped Γ).conv (s.closed 0 Γ) (by
    iterate 5 apply Conv.bind (.refl _)
    exact .bind (.bind (.refl _) (.symm .beta)) (.symm .beta))

def markBody := lam (U 0) fun b => lam (arrow (arrow b)) fun r =>
  lam (sumRule b r) fun total => lam (paths b r) fun ps =>
  lam (MarkedRows.fixed b r) fun power =>
  lam (arrow b) fun d => lam (rows b d) fun t => lam (app r d) fun h => lam (U 0) fun w =>
    let p := lam b fun y => lam (app d y) fun x => arr w (eq x (app t y))
    let k := lam (rows b d) fun f =>
      let line := lam b fun y => eq (app f y) (app t y)
      three power w line (const w (four ps d h f t))
    four total d p h k
def markArgs := all (U 0) fun b => all (arrow (arrow b)) fun r =>
  arr (sumRule b r) (arr (paths b r) (arr (MarkedRows.fixed b r) (withMark b r)))
theorem markChecked : Every .empty (markBody 0) (markArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def atMark := lam markArgs fun step => lam (atMaps sumRule) fun total =>
  lam (atMaps paths) fun ps => lam (atMaps MarkedRows.fixed) fun power =>
  lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun j =>
    five step b (ortho a b j) (three total a b j) (three ps a b j) (three power a b j)
def atMarkArgs := arr markArgs (arr (atMaps sumRule)
  (arr (atMaps paths) (arr (atMaps MarkedRows.fixed) (atMaps withMark))))
theorem atMarkChecked : Every .empty (atMark 0) (atMarkArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def markOp := evaluate (evaluate (atMark 0) (markBody 0) RelativeGluing.displayTotal)
  RelativeGluing.onPaths MarkedRows.productOp
theorem markTyped (Γ : Env) : Judges Γ markOp (atMaps withMark 0) := by
  have h : Judges Γ (Expr.two .app (atMark 0) (markBody 0)) (arr (atMaps sumRule)
      (arr (atMaps paths) (arr (atMaps MarkedRows.fixed) (atMaps withMark))) 0) :=
    (atMarkChecked.app markChecked).closed 0 Γ
  exact ((h.app (RelativeGluing.sumAtTyped Γ)).app
    (pathsTyped Γ)).app (MarkedRows.productTyped Γ)

end RSTT.FlatParameters.Derivation.EdgeComposition
