import FlatParameters.SectionMarks
import FlatParameters.SectionOrthogonal

namespace RSTT.FlatParameters.Derivation.SectionProduct
open TT TT.Form TT.Induction Disjunction Distribute
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open MarkDistribution (mark)
open RelativeGluing (orth arrow)
def values (b t d : Form) := all b fun z => all t (app (app d z))
def markedFamilies (b t d w x : Form) := lam b fun z =>
  lam t fun i => mark (app w z) (two d z i) (two x z i)
def united (b t d w x : Form) := lam b fun z =>
  mark (app w z) (all t (app (app d z))) (app x z)
def boxes (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun a => k (U 0) fun b => k (arr a b) fun j =>
  k (U 0) fun t => k (arr b (arrow t)) fun d => k (arrow b) fun w =>
  k (values b t d) (body a b j t d w)
def test := boxes all fun a b j t d w x =>
  arr (components a b j t (markedFamilies b t d w x)) (orth a b j (united b t d w x))
def testBody := lam markRule fun markEq => lam promote fun ext => lam productRule fun close =>
  boxes lam fun a b j t d w x =>
    let g := markedFamilies b t d w x
    let l := united b t d w x
    let r := product b t g
    let h := lam b fun z => four markEq (app w z) t (app d z) (app x z)
    let p := five ext b (const b (U 0)) l r h
    let c := lam (arrow b) fun f => arr (orth a b j f) (orth a b j l)
    let eqs := induction 0 (arrow b) l (lam (arrow b) fun f => lam (eq l f) fun _ => app c f)
      (lam (orth a b j l) id) r p
    lam (components a b j t g) fun v => app eqs (six close a b j t g v)
def testArgs := arr markRule (arr promote (arr productRule test))
theorem testBodyChecked : Every .empty (testBody 0) (testArgs 0) :=
  validate (by unfold accepts; decide +kernel)


def op := Expr.two .app (evaluate (testBody 0) markOp GlobalChoice.enlarge) productOp
theorem testTyped (Γ : Env) : Judges Γ op (test 0) := by
  have h : Judges Γ (testBody 0) (testArgs 0) := testBodyChecked.closed 0 Γ
  exact ((h.app (markTyped Γ)).app (GlobalChoice.enlargeTyped Γ)).app (productTyped Γ)
end RSTT.FlatParameters.Derivation.SectionProduct
