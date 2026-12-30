import FlatParameters.GlueLiftIdentity

/-! Relative orthogonality of a display follows from that of the base
and total family. Retract the fiber of the projection by transport. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing
set_option maxRecDepth 35000
set_option maxHeartbeats 7500000

def retracts (b r : Form) := all (arrow b) fun d => all (arrow b) fun e =>
  all (familyMap b e d) fun s => all (familyMap b d e) fun t =>
    arr (all b fun i => GluingHorn.triangles (app e i) (app t i) (app s i))
      (arr (app r d) (app r e))
theorem retractsTyped (Γ : Env) : Judges Γ GluingHorn.rowOp (atMaps retracts 0) := by
  have h : Judges Γ GluingHorn.rowOp (GluingHorn.LocalCut.rowRule 0) := GluingHorn.rowTyped Γ
  have sort : Every .empty (atMaps retracts 0) (.univ 1) :=
    validate (by unfold accepts; decide +kernel)
  exact h.conv (sort.closed 0 Γ) (by
    iterate 8 apply Conv.bind (.refl _)
    exact .bind (.symm .beta) (.symm .beta))

def projection (b t p : Form) := lam b fun i => lam (Form.sum (app t i) (app (app p i))) fst
def vertical (b r : Form) :=
  all (arrow b) fun t => all (all b fun i => arr (app t i) (U 0)) fun p =>
  arr (app r t) (arr (app r (indexed b t p)) (all (rows b t) fun f => app r (above b p f)))
def verticalBody := lam (U 0) fun b => lam (arr (arrow b) (U 0)) fun r =>
  lam (fiberRule b r) fun fib => lam (retracts b r) fun ret =>
  lam (arrow b) fun t => lam (all b fun i => arr (app t i) (U 0)) fun p =>
  lam (app r t) fun u => lam (app r (indexed b t p)) fun v => lam (rows b t) fun f =>
    let c := indexed b t p
    let π := projection b t p
    let d := over b c π f
    let e := above b p f
    let s := lam b fun i => lam (two p i (app f i)) fun a =>
      let h := Form.sum (app t i) (app (app p i))
      let g := lam h fst
      pair (Form.fiber h g (app f i)) (pair h (app f i) a) (refl (app f i))
    let l := lam b fun i =>
      let h := Form.sum (app t i) (app (app p i))
      let g := lam h fst
      lam (Form.fiber h g (app f i)) fun z =>
        carry 0 (app t i) (app p i) (fst (fst z)) (snd (fst z)) (app f i) (snd z)
    let k := lam b fun i => lam (two p i (app f i)) refl
    six ret d e s l k (six fib c t π v u f)
def verticalArgs := all (U 0) fun b => all (arr (arrow b) (U 0)) fun r =>
  arr (fiberRule b r) (arr (retracts b r) (vertical b r))

theorem verticalChecked : Every .empty (verticalBody 0) (verticalArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def applyBody := lam verticalArgs fun k => lam (atMaps fiberRule) fun fib =>
  lam (atMaps retracts) fun ret => lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun j =>
    four k b (ortho a b j) (three fib a b j) (three ret a b j)
def applyArgs := arr verticalArgs (arr (atMaps fiberRule) (arr (atMaps retracts) (atMaps vertical)))
theorem applyChecked : Every .empty (applyBody 0) (applyArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def verticalOp := Expr.two .app (evaluate (applyBody 0) (verticalBody 0) (useFibers onPaths))
  GluingHorn.rowOp
theorem verticalTyped (Γ : Env) : Judges Γ verticalOp (atMaps vertical 0) := by
  have h : Judges Γ (.two .app (applyBody 0) (verticalBody 0))
      (arr (atMaps fiberRule) (arr (atMaps retracts) (atMaps vertical)) 0) :=
    (applyChecked.app verticalChecked).closed 0 Γ
  exact (h.app (useFibersTyped (restrictions Γ))).app (retractsTyped Γ)

end RSTT.FlatParameters.Derivation.MarkedRows
