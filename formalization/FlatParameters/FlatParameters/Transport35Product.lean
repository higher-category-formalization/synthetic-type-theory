import FlatParameters.Transport35Combination
import FlatParameters.GlueLiftApplication

/-! Product bases at both sizes. An assignment of lifts on all lines
specializes to vertical lines with the original initial paths. -/

namespace RSTT.FlatParameters.Derivation.Transport35
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

namespace Product
def X := free 0
def A := free 1
def R := free 2
def V := free 3
def W := free 4
def H := free 5
def B := product X I
def family := arrow B 1
def rez := Categories.pointRezk (B 2) (A 2)
def inner := Triangle.inner (B 3) (A 3)
def lines := Categories.coherent (B 4) (A 4)
def chosen := lifts X A 5
def base (Γ : Env) (n : Nat) := (Γ.bind (.univ n)).bind family
def stage (Γ : Env) (n : Nat) := (((base Γ n).bind rez).bind inner).bind lines
def context (Γ : Env) (n : Nat) := (stage Γ n).bind chosen
def present := Sweep.supply I lo P X A
def condition := Faces.condition I TT.simplex TT.edge01 TT.edge12 TT.diagonal P B A

def scope (n : Nat) := [lines,inner,rez,family,.univ n]
def flowTy := all X fun u => TT.hasLocal (mapTo I A (along X u))
def verticals := selected X W
variable (Γ : Env) (n : Nat)

theorem extendsStage : Extends (stage Γ n) (scope n) :=
  Extends.bind (Extends.bind (Extends.bind (Extends.bind (Extends.empty.bind _) _) _) _) _
theorem point : Judges (base Γ n) (X 2) (.univ n) :=
  (Judges.here (a:=.univ n)).wk family
theorem total (Δ : Env) (j : Nat) : Judges (Δ.bind (.univ j)) (B 1) (.univ j) := by
  have h := Judges.sigma (Judges.here (Γ:=Δ) (a:=.univ j))
    (Judges.basic (g:=(Δ.bind (.univ j)).bind (.var 0)) .interval)
  simp only [Nat.max_zero] at h
  exact h
theorem parameter : Judges (Γ.bind (.univ n)) family (.univ (max n 1)) :=
  (total Γ n).fn (.typeU 0)
theorem display : Judges (base Γ n) (A 2) ((B 2).fn (.univ 0)) :=
  Judges.here (a:=family)
theorem factor : Judges (base Γ n) (B 2) (.univ n) :=
  (total Γ n).wk family
theorem rezSort : Judges (base Γ n) rez (.univ (max n 0)) :=
  Display.sectionsTyped (factor Γ n) (Categories.rezkTyped _) (display Γ n)
theorem innerSort : Judges ((base Γ n).bind rez) inner (.univ (max (max 0 n) 0)) := by
  let Δ := (base Γ n).bind rez
  have x := (factor Γ n).wk rez
  have f := (display Γ n).wkFn rez
  have u : Judges (Δ.bind (Triangle.shape.fn (B 3))) (.var 0) (Triangle.shape.fn (B 4)) :=
    Judges.here
  have z := ((f.wkFn _).wkFn Triangle.shape).applyFn ((u.wkFn _).applyFn .here)
  exact .pi ((Triangle.shapeTyped Δ).fn x)
    ((Triangle.hornTestTyped _).applyFn (.lam (Triangle.shapeTyped _) z))
theorem lineSort : Judges (((base Γ n).bind rez).bind inner) lines (.univ (max n 0)) :=
  Transpose.testedTyped 1 (((factor Γ n).wk _).wk _) (Categories.liftsTyped _)
    (((display Γ n).wkFn _).wkFn _)
theorem variableX : Judges (stage Γ n) (X 5) (.univ n) :=
  (((point Γ n).wk _).wk _).wk _
theorem variableB : Judges (stage Γ n) (B 5) (.univ n) :=
  (((factor Γ n).wk _).wk _).wk _
theorem variableA : Judges (stage Γ n) (A 5) ((B 5).fn (.univ 0)) :=
  (((display Γ n).wkFn _).wkFn _).wkFn _
theorem variableR : Judges (stage Γ n) (R 5) (Categories.pointRezk (B 5) (A 5)) :=
  ((Judges.here (Γ:=base Γ n) (a:=rez)).wk _).wk _
theorem variableV : Judges (stage Γ n) (V 5) (Triangle.inner (B 5) (A 5)) :=
  (Judges.here (Γ:=(base Γ n).bind rez) (a:=inner)).wk _
theorem variableW : Judges (stage Γ n) (W 5) (Categories.coherent (B 5) (A 5)) :=
  Judges.here (a:=lines)

variable (hn : n = 0 ∨ n = 1)
include hn
theorem linesAt : Judges (stage Γ n) (allLines X A 5) (.univ n) := by
  refine ofOld ?_ (extendsStage Γ n)
  rcases hn with rfl|rfl <;> exact TT.checked 140 (by decide +kernel)
theorem liftSort : Judges (stage Γ n) chosen (.univ n) := by
  refine ofOld ?_ (extendsStage Γ n)
  rcases hn with rfl|rfl <;> exact TT.checked 140 (by decide +kernel)
theorem supplySort : Judges (stage Γ n) (present 5) (.univ n) := by
  refine ofOld ?_ (extendsStage Γ n)
  rcases hn with rfl|rfl <;> exact TT.checked 140 (by decide +kernel)

end Product
end RSTT.FlatParameters.Derivation.Transport35
