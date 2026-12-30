import FlatParameters.Glue36Ends

/-! Identify both supplied endpoint equivalences with the explicit projections used in the computation. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Ends
open FlatParameters.Directed (equivalence equivalenceTyped)
def a := free 0
def c := free 1
def f := free 2
def t (r : Bool) := gl lo a c f (if r then hi else lo)
def y (r : Bool) := if r then c else a
def k (r : Bool) := read r lo hi a c f
def stage (Γ : Env) := ((Γ.bind (.univ 0)).bind (.univ 0)).bind (arr a c 2)
def value (r : Bool) := equivalence r (a 3) (c 3) (f 3)
def result (r : Bool) := Expr.bind .lam (.univ 0)
  (.bind .lam (.univ 0) (.bind .lam (arr a c 2) (.one .snd (value r))))

theorem β (r : Bool) : Conv (.one .fst (value r)) (k r 3) := by
  cases r <;> exact ((conversion _ _ 100).get (by decide +kernel)).down

variable (Γ : Env)
theorem sorted (r : Bool) : Judges (stage Γ) (isEquiv (t r) (y r) (k r) 3) (.univ 0) := by
  have z : Extends (stage Γ) [arr a c 2,.univ 0,.univ 0] :=
    Extends.bind (Extends.bind (Extends.empty.bind _) _) _
  cases r <;> exact ofOld (TT.checked 120 (by decide +kernel)) z

theorem proof (r : Bool) : Judges (stage Γ) (.one .snd (value r)) (isEquiv (t r) (y r) (k r) 3) := by
  have u : Judges (stage Γ) (a 3) (.univ 0) :=
    ((Judges.here (Γ:=Γ) (a:=.univ 0)).wk (.univ 0)).wk _
  have v : Judges (stage Γ) (c 3) (.univ 0) := (Judges.here (a:=.univ 0)).wk _
  have w : Judges (stage Γ) (f 3) ((a 3).fn (c 3)) := .here
  have h : Judges (stage Γ) (value r) (equivType (t r 3) (y r 3)) := by
    cases r <;> exact equivalenceTyped _ u v w
  have p : Judges (stage Γ) (.one .snd (value r))
      (invertible (t r 3) (y r 3) (.one .fst (value r))) := by
    cases r <;> exact .snd h
  cases r <;> exact p.conv (sorted Γ _) (GluingHorn.mapCongr (.refl _) (.refl _) (β _))

theorem projectionTyped (r : Bool) : Judges Γ (result r) (projection r lo hi 0) := by
  have u : Judges ((Γ.bind (.univ 0)).bind (.univ 0)) (arr a c 2) (.univ 0) :=
    ((Judges.here (Γ:=Γ) (a:=.univ 0)).wk (.univ 0)).fn .here
  cases r <;> exact .lam (.typeU 0) (.lam (.typeU 0) (.lam u (proof Γ _)))
end Ends

end RSTT.FlatParameters.Derivation.Glue36
