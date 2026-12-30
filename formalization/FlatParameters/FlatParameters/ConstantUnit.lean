import FlatParameters.ConstantLocal

namespace RSTT.FlatParameters.Stationary
open TT Form Derivation Realization
set_option maxRecDepth 43000
set_option maxHeartbeats 15500000

def w := free 3
def x := free 4
def j := free 5
def lifts := TT.hasLocal family 3
def ext (Γ : Env) := ((base Γ).bind lifts).bind (Z 4)
def chosen := fst (app w x)
def localProof := snd (snd (app w x))
def firstPath := fst (snd (app w x))

theorem left (Γ : Env) : Judges (base Γ) (.var 2) Realization.U :=
  ((Judges.here (a:=Realization.U)).wk _).wk _
theorem liftType (Γ : Env) : Judges (base Γ) lifts (.univ 0) := by
  have h : Judges ((base Γ).bind LocalSelection.edge) (TT.hasLocal (free 0) 1) (.univ 0) :=
    ofOld (g:=[LocalSelection.edge]) (TT.checked 100 (by decide +kernel)) (Extends.empty.bind _)
  exact h.inst (.lam (.basic .interval) ((left Γ).wk I))

theorem value (Γ : Env) : Judges (ext Γ) (.var 4) Realization.U :=
  ((left Γ).wk lifts).wk _
theorem familyAt (Γ : Env) : Judges (ext Γ) (family 5) LocalSelection.edge :=
  .lam (.basic .interval) ((value Γ).wk I)
theorem input (Γ : Env) : Judges (ext Γ) (.var 0) (app family Form.lo 5) :=
  (Judges.here (a:=Z 4)).conv ((familyAt Γ).applyFn (.basic .lo)) (.symm .beta)
def values := sum (TT.dsections family) fun f =>
  Form.prod (eq (app f Form.lo) x) (TT.localEdge family f)
theorem valuesTyped (Γ : Env) : Judges (ext Γ) (app w x 5) (values 5) :=
  ((Judges.here (Γ:=base Γ) (a:=lifts)).wk (Z 4)).app (input Γ)
theorem chosenTyped (Γ : Env) : Judges (ext Γ) (chosen 5) (I.fn (.var 4)) :=
  (valuesTyped Γ).fst.conv (Judges.fn (.basic .interval) (value Γ)) (.bind (.refl _) .beta)

def comparison := evaluate (evaluate (.two .app result (.var 4)) (.var 3) (.var 2))
  (chosen 5) (localProof 5)

def pathType := all Form.I fun i => all Form.I fun k => eq (app chosen i) (app chosen k)
theorem comparisonTyped (Γ : Env) : Judges (ext Γ) comparison (pathType 5) := by
  have r := (constantTyped (ext Γ)).app (value Γ)
  have g := (((Judges.here (Γ:=Γ.bind Realization.U) (a:=sg)).wk rz).wk lifts).wk (Z 4)
  have u := ((Judges.here (Γ:=(Γ.bind Realization.U).bind sg) (a:=rz)).wk lifts).wk (Z 4)
  have t := ((r.app g).app u).app (chosenTyped Γ)
  exact t.app (valuesTyped Γ).snd.snd

def pointPath := concat 0 (Z 6) (app chosen j 6) (app chosen Form.lo 6) (x 6)
  (evaluate (comparison.wk 0) (.var 0) (.basic .lo)) (firstPath 6)
theorem pointPathTyped (Γ : Env) : Judges ((ext Γ).bind I) pointPath
    (eq (app chosen j) x 6) := by
  have v := (chosenTyped Γ).wkFn I
  have p := ((comparisonTyped Γ).wk I).app (Judges.here (a:=I))
  have u := ((valuesTyped Γ).snd.fst).wk I
  exact Judges.concat ((value Γ).wk I) (v.applyFn .here) (v.applyFn (.basic .lo))
    (Judges.here.wk I) (p.app (.basic .lo)) u

def onLifts := Expr.bind .lam Realization.U (.bind .lam sg (.bind .lam rz
  (.bind .lam lifts (.bind .lam (Z 4) (.bind .lam I pointPath)))))
def rule := all (Form.U 0) fun X => arr (TT.segal X) (arr (TT.rezk X)
  (all (TT.hasLocal (lam Form.I fun _ => X)) fun H =>
    all X fun y => all Form.I fun i => eq (app (fst (app H y)) i) y))

theorem ruleTyped (Γ : Env) : Judges Γ onLifts (rule 0) :=
  .lam (.typeU 0) (.lam (sgTyped Γ) (.lam (rzTyped Γ) (.lam (liftType Γ)
    (.lam ((left Γ).wk lifts) (.lam (.basic .interval) (pointPathTyped Γ))))))

end RSTT.FlatParameters.Stationary
