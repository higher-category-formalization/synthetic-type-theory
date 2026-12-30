import FlatParameters.BasedValues
import FlatParameters.Paths
import FlatParameters.FiberSegal

namespace RSTT.FlatParameters.Derivation.Limits
open TT Form
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

def values (a u b x i : Form) :=
  Form.sum (app u i) fun y => all (eq b i) fun p =>
    eq y (app (lam (eq b i) (Induction.carry 0 a u b x i)) p)
def segalGoal := all (U 0) fun a => all (arr a (U 0)) fun u =>
  all a fun b => all (app u b) fun x => all a fun i =>
    arr (TT.segal (app u i)) (TT.segal (values a u b x i))
def fam := arr (free 0) (U 0) 1
def atZero := app (free 1) (free 2) 3
def source := app (free 1) (free 4) 5
def seg := TT.segal (app (free 1) (free 4)) 5
def base (Γ : Env) := ((((Γ.bind univ).bind fam).bind (.var 1)).bind atZero).bind (.var 3)
def condition := eq (free 2) (free 4) 6
def movePoint := lam (eq (free 2) (free 4))
  (Induction.carry 0 (free 0) (free 1) (free 2) (free 3) (free 4)) 6

theorem moveTyped (Γ : Env) :
    Judges ((base Γ).bind seg) movePoint (condition.fn (source.wk 0)) := by
  let Δ := (base Γ).bind seg
  have a : Judges Δ (.var 5) univ := ((((Judges.here.wk _).wk _).wk _).wk _).wk _
  have b : Judges Δ (.var 3) (.var 5) := ((Judges.here.wk _).wk _).wk _
  have i : Judges Δ (.var 1) (.var 5) := Judges.here.wk _
  have t : Judges Δ condition univ := .ident a b i
  have u : Judges (Δ.bind condition) (.var 5) ((Expr.var 6).fn univ) :=
    ((((Judges.here.wk _).wk _).wk _).wk _).wk _
  have v : Judges ((Δ.bind condition).bind (.var 6)) (.two .app (.var 6) (.var 0)) univ :=
    (u.wkFn _).applyFn .here
  have x : Judges (Δ.bind condition) (.var 3) (.two .app (.var 5) (.var 4)) :=
    ((Judges.here.wk _).wk _).wk _
  exact .lam t (Judges.transport (a.wk _) (b.wk _) v x (i.wk _) .here)

def term := Expr.bind .lam univ (.bind .lam fam (.bind .lam (.var 1)
  (.bind .lam atZero (.bind .lam (.var 3) (.bind .lam seg
    (evaluate (evaluate atHorn (source.wk 0) (.var 0)) condition movePoint))))))

theorem termTyped (Γ : Env) : Judges Γ term (segalGoal 0) := by
  have d : Judges (Γ.bind univ) fam (.univ 1) := Judges.fn (i:=0) (a:=.var 0) (Judges.here (Γ:=Γ) (a:=univ)) (.typeU 0)
  have b : Judges ((Γ.bind univ).bind fam) (.var 1) univ := Judges.here.wk _
  have u : Judges ((Γ.bind univ).bind fam) (.var 0) ((Expr.var 1).fn univ) := .here
  have x : Judges (((Γ.bind univ).bind fam).bind (.var 1)) atZero univ :=
    (u.wkFn _).applyFn .here
  have a : Judges ((((Γ.bind univ).bind fam).bind (.var 1)).bind atZero) (.var 3) univ :=
    (b.wk _).wk _
  have t : Judges (base Γ) source univ := (((u.wkFn _).wkFn _).wkFn _).applyFn .here
  have r : Judges (base Γ) seg univ := Triangle.segalTyped t
  let Δ := (base Γ).bind seg
  have z : Judges Δ condition univ :=
    .ident (a.wk _|>.wk _) (((Judges.here.wk _).wk _).wk _) (Judges.here.wk _)
  have c := ((atHornTyped Δ).app (t.wk seg)).app (Judges.here (Γ:=base Γ) (a:=seg))
  exact .lam (.typeU _) (.lam d (.lam b (.lam x (.lam a (.lam r ((c.app z).app (moveTyped Γ)))))))

end RSTT.FlatParameters.Derivation.Limits
