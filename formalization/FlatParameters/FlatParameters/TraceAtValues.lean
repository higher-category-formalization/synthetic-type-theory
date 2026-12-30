import FlatParameters.MarkedValues
import FlatParameters.PrincipalComposition

namespace RSTT.FlatParameters.Realization
open TT Form Derivation
set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

def valFam := valueFamily (free 0) (free 3)
def z0 := eq Form.lo (free 4) 5
def v0 := app (free 0) (free 4) 5

theorem valFamTyped (Γ : Env) : Judges (context Γ) (valFam 4) LocalSelection.edge := by
  let Δ := (context Γ).bind I
  have i : Judges Δ (.var 0) I := .here
  have a : Judges Δ (.var 4) (I.fn (.univ 0)) := (lineAt Γ).wk _
  have x : Judges Δ (.var 1) (.two .app (.var 4) (.basic .lo)) := (inputAt Γ).wk _
  have u : Judges Δ v0 (.univ 0) := a.applyFn i
  have z : Judges Δ z0 (.univ 0) := .ident (.basic .interval) (.basic .lo) i
  have b : Judges ((Δ.bind z0).bind I) (.two .app (.var 6) (.var 0)) (.univ 0) :=
    ((a.wkFn _).wkFn _).applyFn .here
  have l : Judges Δ (lam (eq Form.lo (free 4))
      (Induction.carry 0 Form.I (free 0) Form.lo (free 3) (free 4)) 5) (z0.fn v0) :=
    .lam z (Judges.transport (.basic .interval) (.basic .lo) b (x.wk _) (i.wk _) .here)
  have y : Judges ((Δ.bind v0).bind (z0.wk 0)) (.var 1) ((v0.wk 0).wk 0) :=
    Judges.here.wk _
  exact .lam (.basic .interval) (.sigma u (.pi (z.wk _)
    (.ident ((u.wk _).wk _) y (((l.wkFn _).wkFn _).applyFn .here))))

theorem betaSegal {a b : Expr} (h : Conv a b) :
    Conv (Horn.segalType a) (Horn.segalType b) := by
  have v := convSub (s:=replaceAt 0 a) (t:=replaceAt 0 b) (by
    intro i
    cases i with
    | zero => exact h
    | succ i => exact .refl _) (Horn.segalType (.var 0))
  rw [Horn.sub_segalType,Horn.sub_segalType] at v
  exact v

theorem valSegal (Γ : Env) :
    Judges (context Γ) atEvery (CutComposition.segal valFam 4) := by
  have q : Judges ((context Γ).bind I) (.two .app ((valFam 4).wk 0) (.var 0)) (.univ 0) :=
    ((valFamTyped Γ).wk _).app (.here (a:=I))
  have k := Judges.pi (Judges.basic .interval) (Triangle.segalTyped q)
  exact (atEveryTyped Γ).conv k (.bind (.refl _) (betaSegal (a:=anchored (free 0) (free 3) (free 4) 5)
    (b:=app valFam (free 4) 5) (.symm .beta)))

def valComposition := evaluate Principal.composition (valFam 4) atEvery
theorem valCompositionTyped (Γ : Env) :
    Judges (context Γ) valComposition (Principal.joinedAt valFam 4) :=
  ((Principal.compositionTyped (context Γ)).app (valFamTyped Γ)).app (valSegal Γ)

end RSTT.FlatParameters.Realization
