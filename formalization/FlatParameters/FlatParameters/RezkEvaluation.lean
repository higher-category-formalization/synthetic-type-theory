import FlatParameters.LocalClosure
import FlatParameters.LocalCriterion

/-! The family of pointed sections used in the uniqueness comparison.
The equalities at the chosen endpoint are fields of the type. -/
namespace RSTT.FlatParameters.Pointed
open TT Derivation
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

open Form

def vertex := app (TT.inr TT.longR' TT.collapse) (constant .star) 0
def result := Expr.two .app
  (evaluate (PointedRezk.preservation 0) (TT.walking 0) vertex) (.basic .interval)
def statement := all (pow (U 0)) fun a =>
  arr (all I fun i => TT.rezk (app a i))
    (all I fun i => all (app a i) fun x =>
      TT.rezk (sum (TT.dsections a) fun f => eq (app f i) x))

def given (a : Form) := all I fun i => TT.rezk (app a i)
def initial := all (pow (U 0)) fun a =>
  arr (given a) (all (app a lo) fun x => TT.rezk (LocalSelection.pointed a x))

def raw : Expr :=
  let t : Script := fun _ => embed (TT.walking 0)
  let d : Script := fun _ => .basic .interval
  (Script.piT (Script.arr d (Script.U 0)) fun p =>
    Script.arr (Script.piT d fun x => PointedRezk.localType t (Script.app p x))
      (Script.piT d fun x => Script.piT (Script.app p x) fun u =>
        let e := Script.piT d (Script.app p)
        PointedRezk.localType t (Script.fiberT e (Script.lam e fun f => Script.app f x) u))).read

theorem vertexTyped (Γ : Env) : Judges Γ vertex (TT.walking 0) :=
  closed (TT.checked 115 rfl) Γ

theorem rawTyped (Γ : Env) : Judges Γ result raw :=
  (((PointedRezk.preservationTyped Γ 0).app (closed TT.walking_typed Γ)).app
    (vertexTyped Γ)).app (.basic .interval)

theorem computation : Conv raw (statement 0) :=
  ((conversion _ _ 90).get (by decide +kernel)).down

theorem rezk (Γ : Env) : Judges Γ result (statement 0) :=
  (rawTyped Γ).conv (closed (TT.checked 138 rfl) Γ : Judges Γ (statement 0) (.univ 1))
    computation

end RSTT.FlatParameters.Pointed
