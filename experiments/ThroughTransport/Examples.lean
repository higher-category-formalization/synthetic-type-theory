import FlatParameters.Glue36Through

/-! Test the explicit endpoint formula on an arbitrary product base. -/
namespace ThroughTransportExamples
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT TT.Form TT.Induction Disjunction
open Glue36 Glue36.Open
set_option maxRecDepth 28000
set_option maxHeartbeats 4200000

def atHeight (d j z : Form) := two (Glue36.shift x a w d) j (two (climb x a w d) j z)
def result := all x fun d => all I fun j =>
  all (app (Transport35.vertical x a d) lo) fun z =>
    eq (app (fst (two (Transport35.selected x w) d z)) hi)
      (atHeight d j z)

example (Γ : Env) (n : Nat) : Judges (context Γ n) Glue36.Open.through
    ((Categories.pointRezk (base 3) (a 3)).fn ((Triangle.inner (base 3) (a 3)).fn
      ((shiftLaw x a w 3).fn (throughLaw x a w 3)))) :=
  Glue36.Open.throughTyped Γ n

example (Γ : Env) (n : Nat) {r k s : Expr}
    (hr : Judges (context Γ n) r (Categories.pointRezk (base 3) (a 3)))
    (hk : Judges (context Γ n) k (Triangle.inner (base 3) (a 3)))
    (hs : Judges (context Γ n) s (shiftLaw x a w 3)) :
    Judges (context Γ n) (.two .app (evaluate Glue36.Open.through r k) s) (throughLaw x a w 3) :=
  (((Glue36.Open.throughTyped Γ n).applyFn hr).applyFn hk).applyFn hs

example : Conv (throughLaw x a w 3) (result 3) :=
  .bind (.refl _) (.bind (.refl _) (.bind (.refl _)
    (.two (.trans (.two .beta (.refl _)) .beta) (.refl _))))

example (Γ : Env) (n : Nat) : Judges (context Γ n) (shiftLaw x a w 3) (.univ n) :=
  ShiftTest.typed Γ n

end ThroughTransportExamples
