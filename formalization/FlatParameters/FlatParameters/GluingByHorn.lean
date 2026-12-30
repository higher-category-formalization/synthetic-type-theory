import FlatParameters.GluingDisplay
import FlatParameters.GluingInnerCut

/-! The display restriction criterion at the actual horn inclusion. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 24000
set_option maxHeartbeats 3400000

def projectionAt (c p : Form) := lam (Form.sum c (app p)) fst
def glued (c p q : Form) := Form.sum c fun y =>
  arr q (Form.fiber (Form.sum c (app p)) (projectionAt c p) y)
def onRows (c d q : Form) :=
  lam TT.simplex fun t => glued c (app d t) (app q t)
def projected (d q f : Form) :=
  lam TT.simplex fun t => arr (app q t) (two d t (app f t))
def byValue (c : Form) := arr TT.simplex (arr c (U 0))

def viaIncl (p : Form) :=
  let v := all TT.simplex (app p)
  isEquiv v (all TT.horn (app (compose TT.horn p TT.incl)))
    (lam v fun f => compose TT.horn f TT.incl)

def displayTest (test : Form → Form) :=
  all (U 0) fun c => all (byValue c) fun d =>
  all (arr TT.simplex (U 0)) fun q => arr (TT.segal c)
    (arr (all (arr TT.simplex c) fun f => test (projected d q f)) (test (onRows c d q)))

def byHorn := Expr.two .app (evaluate displayOp (TT.horn 0) (TT.simplex 0)) (TT.incl 0)

theorem viaInclTyped (Γ : Env) : Judges Γ byHorn (displayTest viaIncl 0) := by
  have h : Judges Γ (TT.horn 0) (.univ 0) := closed (TT.checked 85 rfl) Γ
  have t : Judges Γ (TT.simplex 0) (.univ 0) := closed (TT.checked 75 rfl) Γ
  have j : Judges Γ (TT.incl 0) ((TT.horn 0).fn (TT.simplex 0)) := closed (TT.checked 85 rfl) Γ
  exact (((displayTyped Γ).app h).app t).app j

theorem testSorted (Γ : Env) : Judges Γ (displayTest hornOn 0) (.univ 1) :=
  closed (TT.checked 160 (by decide +kernel)) Γ

def rowIn := projected (free 1) (free 2) (free 4)
def rowOut := onRows (free 0) (free 1) (free 2)

theorem displayBeta : Conv (displayTest viaIncl 0) (displayTest hornOn 0) := by
  iterate 4 apply Conv.bind (.refl _)
  apply Conv.bind
  · apply Conv.bind (.refl _)
    refine Conv.trans (y := Triangle.innerOn rowIn 5) ?_ (.symm .beta)
    let d := rowIn
    let t := all TT.simplex (app d)
    have h : Conv (all TT.horn (app (compose TT.horn d TT.incl)) 5)
        (all TT.horn (fun i => app d (fst i)) 5) :=
      .bind (.refl _) (.trans .beta (.two (.refl _) .beta))
    have u : Conv (lam t (fun f => compose TT.horn f TT.incl) 5)
        (lam t (fun f => lam TT.horn fun i => app f (fst i)) 5) :=
      .bind (.refl _) (.bind (.refl _) (.two (.refl _) .beta))
    exact mapCongr (.refl (t 5)) h u
  · refine Conv.trans (y := Triangle.innerOn rowOut 5) ?_ (.symm .beta)
    let d := rowOut
    let t := all TT.simplex (app d)
    have h : Conv (all TT.horn (app (compose TT.horn d TT.incl)) 5)
        (all TT.horn (fun i => app d (fst i)) 5) :=
      .bind (.refl _) (.trans .beta (.two (.refl _) .beta))
    have u : Conv (lam t (fun f => compose TT.horn f TT.incl) 5)
        (lam t (fun f => lam TT.horn fun i => app f (fst i)) 5) :=
      .bind (.refl _) (.bind (.refl _) (.two (.refl _) .beta))
    exact mapCongr (.refl (t 5)) h u

theorem byHornTyped (Γ : Env) : Judges Γ byHorn (displayTest hornOn 0) :=
  (viaInclTyped Γ).conv (testSorted Γ) displayBeta

end RSTT.FlatParameters.Derivation.GluingHorn
