import FlatParameters.ShortInd

/-! A coherent pair of homotopies gives one path in the type
of matching sections. The endpoint equality is not assumed unique. -/
namespace RSTT.FlatParameters.Derivation.ShortSeam
open TT TT.Form TT.Induction Disjunction Horn
open Relative (links)
set_option maxRecDepth 28000
set_option maxHeartbeats 5400000

def matchAt (b e f g : Form) := eq (app f e) (app g b)
def rest (i b e a f : Form) := sum (arr i (app a e)) (matchAt b e f)
def seams (i b e a : Form) := sum (all i (app a)) (rest i b e a)
def record (i b e a f g p : Form) :=
  pair (seams i b e a) f (pair (rest i b e a f) g p)
def square (b e a f f' g g' l k p p' : Form) :=
  eq (chain 0 (app a e) (app f e) (app f' e) (app g' b) (app l e) p')
     (chain 0 (app a e) (app f e) (app g b) (app g' b) p (app k b))

def finalStep (i b e a f f' g g' l k : Form) :=
  all (matchAt b e f g) fun p => all (matchAt b e f' g') fun p' =>
    arr (square b e a f f' g g' l k p p')
      (eq (record i b e a f g p) (record i b e a f' g' p'))

def rows (i b e a f f' l : Form) :=
  all (arr i (app a e)) fun g => all (arr i (app a e)) fun g' =>
  all (links i g g') (finalStep i b e a f f' g g' l)

def reflexive (i b e a f g : Form) :=
  let t := matchAt b e f g
  let x := app f e
  let y := app g b
  lam t fun p => lam t fun q =>
  lam (square b e a f f g g (Relative.pointed i f) (Relative.pointed i g) p q) fun s =>
    let u := chain 0 (app a e) x x y (refl x) q
    let d := induction 0 (app a e) x
      (lam (app a e) fun z => lam (eq x z) fun v =>
        eq (chain 0 (app a e) x x z (refl x) v) v)
      (refl (refl x)) y q
    let h := chain 0 t p u q (back 0 t u p s) d
    induction 0 t p (lam t fun z => lam (eq p z) fun _ =>
      eq (record i b e a f g p) (record i b e a f g z)) (refl (record i b e a f g p)) q h

def params (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form) :=
  bind (U 0) fun i => bind i fun b => bind i fun e => bind (arr i (U 0)) fun a =>
  bind (all i (app a)) fun f => bind (all i (app a)) fun f' =>
  bind (arr i (app a e)) fun g => bind (arr i (app a e)) fun g' =>
  bind (matchAt b e f g) fun p => bind (matchAt b e f' g') fun p' =>
  bind (links i f f') fun l => bind (links i g g') (body i b e a f f' g g' p p' l)

def goal := params all fun i b e a f f' g g' p p' l k =>
  arr (square b e a f f' g g' l k p p')
    (eq (record i b e a f g p) (record i b e a f' g' p'))

def termBody := lam homInd fun ind =>
  params lam fun i b e a f f' g g' p p' l k =>
    let tg := arr i (app a e)
    let tf := all i (app a)
    let data := lam tf fun u =>
      let inner := lam tg fun v => lam tg fun w =>
        lam (links i v w) (finalStep i b e a u u v w (Relative.pointed i u))
      four ind i (lam i fun _ => app a e) inner (lam tg (reflexive i b e a u))
    let outer := lam tf fun u => lam tf fun v => lam (links i u v) (rows i b e a u v)
    six (six ind i a outer data f f') l g g' k p p'

theorem termChecked : Every .empty (termBody 0) (arr homInd goal 0) :=
  validate (by unfold accepts; decide +kernel)

def term := Expr.two .app (termBody 0) op
theorem typed (Γ : Env) : Judges Γ term (goal 0) := (termChecked.app ready).closed 0 Γ

end RSTT.FlatParameters.Derivation.ShortSeam
