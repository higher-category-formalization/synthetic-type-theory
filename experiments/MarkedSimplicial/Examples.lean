import FlatParameters.MarkedSimplicial

/-! Take interval-indexed matching paths and display the transported
matching condition explicitly. -/
namespace RSTT.FlatParameters.Derivation.MarkedSimplicialClient
open TT TT.Form TT.Induction

def matching (a b f x t y h : Form) :=
  let d := lam b (Form.fiber a f)
  Form.sum (app d y) fun r => all I fun i =>
    eq (carry 0 b d y r x (app h i)) t
def target (s : Form) := all (U 0) fun a => all (U 0) fun b =>
  all (arr a b) fun f => arr (app s a) (arr (app s b)
    (all b fun x => all (Form.fiber a f x) fun t => all b fun y =>
    all (arr I (eq y x)) fun h => app s (matching a b f x t y h)))

example (Γ : Env) : Judges Γ (.two .app MarkedRows.simpleOp (I 0))
    (target GluingHorn.simpleCode 0) :=
  (MarkedRows.simpleTyped Γ).app (.basic .interval)

example (Γ : Env) : Judges (Γ.lock LICS.Mode.flat) MarkedRows.underOp (MarkedRows.underLocal 0) :=
  MarkedRows.underTyped _
end RSTT.FlatParameters.Derivation.MarkedSimplicialClient
