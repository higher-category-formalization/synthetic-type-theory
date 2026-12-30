import FlatParameters.ConstantLine

namespace RSTT.FlatParameters.Stationary
open TT Form Derivation Realization
set_option maxRecDepth 43000
set_option maxHeartbeats 15500000

def Z := free 0
def s := free 3
def sg := TT.segal Z 1
def rz := TT.rezk Z 2
def sect := arr Form.I Z 3
def family := lam Form.I fun _ => Z
def atZero := app s Form.lo
def base (Γ : Env) := ((Γ.bind Realization.U).bind sg).bind rz
def stage (Γ : Env) := (base Γ).bind sect

theorem sgTyped (Γ : Env) : Judges (Γ.bind Realization.U) sg Realization.U :=
  Triangle.segalTyped (Judges.here (a:=Realization.U))
theorem completeTyped (Γ : Env) : Judges (Γ.bind Realization.U) Categories.complete Realization.U :=
  ofOld (g:=[Realization.U]) (TT.checked 130 (by decide +kernel)) (Extends.empty.bind _)

theorem rzTyped (Γ : Env) : Judges ((Γ.bind Realization.U).bind sg) rz Realization.U :=
  (completeTyped Γ).wk sg
theorem sectTyped (Γ : Env) : Judges (base Γ) sect Realization.U :=
  Judges.fn (.basic .interval) (((Judges.here (a:=Realization.U)).wk _).wk _)

theorem ZTyped (Γ : Env) : Judges (stage Γ) (.var 3) Realization.U :=
  (((Judges.here (a:=Realization.U)).wk _).wk _).wk _
theorem sTyped (Γ : Env) : Judges (stage Γ) (.var 0) (I.fn (.var 3)) :=
  Judges.here (a:=sect)
theorem atZeroTyped (Γ : Env) : Judges (stage Γ) (atZero 4) (.var 3) :=
  (sTyped Γ).applyFn (.basic .lo)
theorem familyTyped (Γ : Env) : Judges (stage Γ) (family 4) LocalSelection.edge :=
  .lam (.basic .interval) ((ZTyped Γ).wk _)

def segTerm := Expr.bind .lam I (.var 3)
def rezTerm := Expr.bind .lam I (.var 2)
theorem segTermTyped (Γ : Env) : Judges (stage Γ) segTerm (Realization.segal family 4) := by
  have h : Judges (stage Γ) (Realization.segal family 4) (.univ 0) :=
    Judges.pi (.basic .interval) (Triangle.segalTyped (((familyTyped Γ).wkFn I).applyFn .here))
  have j := (((Judges.here (Γ:=Γ.bind Realization.U) (a:=sg)).wk rz).wk sect).wk I
  have β := betaSegal (a:=Z 5) (b:=app family (free 4) 5) (.symm .beta)
  exact (Judges.lam (.basic .interval) j).conv h (.bind (.refl _) β)

theorem rezTermTyped (Γ : Env) : Judges (stage Γ) rezTerm (Pointed.given family 4) := by
  have h : Judges (stage Γ) (Pointed.given family 4) (.univ 0) :=
    by
      have z := (((familyTyped Γ).wkFn I).applyFn (Judges.here (a:=I)))
      have r : Judges (((stage Γ).bind I).bind Realization.U) Categories.complete (.univ 0) :=
        completeTyped _
      exact .pi (.basic .interval) (r.inst z)
  have j := ((Judges.here (Γ:=(Γ.bind Realization.U).bind sg) (a:=rz)).wk sect).wk I
  have β : Conv (TT.rezk Z 5) (TT.rezk (app family (free 4)) 5) := by
    have q := convSub (s:=replaceAt 0 (Z 5)) (t:=replaceAt 0 (app family (free 4) 5))
      (by
        intro i
        cases i with
        | zero => exact .symm .beta
        | succ i => exact .refl _) Categories.complete
    exact q
  exact (Judges.lam (.basic .interval) j).conv h (.bind (.refl _) β)

def diagram := evaluate Push.walkingMap (.var 3) (.var 1)
theorem diagramTyped (Γ : Env) : Judges (stage Γ) diagram (Push.diagrams Z 4) :=
  ((Push.walkingNullity _).app (ZTyped Γ)).app (Judges.here.wk _)

def arg := app family Form.lo 4
theorem atZeroValue (Γ : Env) : Judges (stage Γ) (atZero 4) arg :=
  (atZeroTyped Γ).conv ((familyTyped Γ).applyFn (.basic .lo)) (.symm .beta)

end RSTT.FlatParameters.Stationary
