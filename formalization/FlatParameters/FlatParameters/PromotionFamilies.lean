import FlatParameters.PromotionComputed

namespace RSTT.FlatParameters.Derivation.Promotion.Squares
open TT TT.Form TT.Induction Disjunction Horn Geometry Computation
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def X := free 0
def A := free 1
def R := free 2
def V := free 3
def W := free 4
def Q := free 5
def Y := lam I fun i => lam I fun j => app A (two Q i j)
def parameter := arr X (U 0) 1
def completeness := Categories.pointRezk (X 2) (A 2)
def innerness := Triangle.inner (X 3) (A 3)
def choices := Categories.coherent (X 4) (A 4)
def plane := (X 5).power.power
def base (Γ : Env) (n : Nat) := (Γ.bind (.univ n)).bind parameter
def stage (Γ : Env) (n : Nat) := (((base Γ n).bind completeness).bind innerness).bind choices
def context (Γ : Env) (n : Nat) := (stage Γ n).bind plane

variable (Γ : Env) (n : Nat)
theorem pointTyped : Judges (base Γ n) (X 2) (.univ n) :=
  (Judges.here (a:=.univ n)).wk parameter
theorem familyTyped : Judges (base Γ n) (A 2) ((X 2).fn (.univ 0)) :=
  Judges.here (a:=parameter)
theorem completenessTyped : Judges (base Γ n) completeness (.univ (max n 0)) :=
  Display.sectionsTyped (pointTyped Γ n) (Categories.rezkTyped _) (familyTyped Γ n)
theorem innernessTyped : Judges ((base Γ n).bind completeness) innerness
    (.univ (max (max 0 n) 0)) := by
  let Δ := (base Γ n).bind completeness
  have t := Triangle.shapeTyped Δ
  have x := (pointTyped Γ n).wk completeness
  have f := (familyTyped Γ n).wkFn completeness
  have u : Judges (Δ.bind (Triangle.shape.fn (X 3))) (.var 0) (Triangle.shape.fn (X 4)) :=
    Judges.here
  have z := ((f.wkFn _).wkFn Triangle.shape).applyFn ((u.wkFn _).applyFn .here)
  exact .pi (t.fn x) ((Triangle.hornTestTyped _).applyFn (.lam (Triangle.shapeTyped _) z))

theorem choicesTyped : Judges (((base Γ n).bind completeness).bind innerness) choices
    (.univ (max n 0)) :=
  Transpose.testedTyped 1 (((pointTyped Γ n).wk _).wk _) (Categories.liftsTyped _)
    (((familyTyped Γ n).wkFn _).wkFn _)

theorem planeTyped : Judges (stage Γ n) plane (.univ n) :=
  (((((pointTyped Γ n).wk _).wk _).wk _).power).power

theorem baseAt : Judges (context Γ n) (X 6) (.univ n) :=
  ((((pointTyped Γ n).wk _).wk _).wk _).wk _
theorem atFamily : Judges (context Γ n) (A 6) ((X 6).fn (.univ 0)) :=
  ((((familyTyped Γ n).wkFn _).wkFn _).wkFn _).wkFn _
theorem atComplete : Judges (context Γ n) (R 6) (Categories.pointRezk (X 6) (A 6)) :=
  (((Judges.here (Γ:=base Γ n) (a:=completeness)).wk _).wk _).wk _
theorem atInner : Judges (context Γ n) (V 6) (Triangle.inner (X 6) (A 6)) :=
  ((Judges.here (Γ:=(base Γ n).bind completeness) (a:=innerness)).wk _).wk _
theorem atChoices : Judges (context Γ n) (W 6) (Categories.coherent (X 6) (A 6)) :=
  (Judges.here (Γ:=((base Γ n).bind completeness).bind innerness) (a:=choices)).wk _
theorem atPlane : Judges (context Γ n) (Q 6) (X 6).power.power :=
  Judges.here (a:=plane)

end RSTT.FlatParameters.Derivation.Promotion.Squares
