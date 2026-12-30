import FlatParameters.GlobalRepeat

namespace RSTT.FlatParameters.Derivation.Promotion.DiagramTest
open TT TT.Form TT.Induction Disjunction Horn Geometry Extension
set_option maxRecDepth 32000
set_option maxHeartbeats 9400000

def ii := free 0
def oo := free 1
def pp := free 2
def tt := free 3
def generic :=
  let entries := [input ii oo 3, localInput ii 2, ii 1, U 0 0]
  entries.foldr (fun x s => Scope.bind s x) Scope.empty
def goal := comparison ii pp tt 4
theorem goalTyped : Every generic.env goal (.univ 1) := by
  have h := ((check (colimits 100) generic (embed goal) (.univ 1)).get (by decide +kernel)).down
  rw [raw_embed] at h
  exact h
open Transpose (add)
def actual :=
  add (add (add (add (fun _ => Expr.univ 0) (I 0)) (lo 0)) (P 0)) (T 0)
theorem replaceData (Γ : Env) : SubOK generic.env Γ actual := by
  unfold generic actual
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (testTyped Γ)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (pTyped Γ)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (.basic .lo))
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (.basic .interval))
  intro k a ρ z
  cases z.1

theorem repeatedTyped (Γ : Env) : Judges Γ restore (comparison I P T 0) := by
  have h : Rises 0 generic.env generic.env := by
    iterate 4 apply Rises.snoc
    exact Rises.empty 0 _
  have b : Judges Γ (comparison I P T 0) (.univ 1) :=
    (goalTyped h).replace (replaceData Γ)
  exact (returnTyped Γ).conv b returned

def perLine (i h u : Form) := lam i fun j => app h (app u j)
def perSquare (i h z : Form) := lam i fun j => lam i fun k => app h (two z j k)
def edges (i x h : Form) := lam (arr i x) fun u => Geometry.edge i (perLine i h u)
def labeled (i o x h q : Form) :=
  all (arr i x) fun u =>
    let a := perLine i h u
    all (app a o) fun y => Form.sum (Geometry.edge i a) fun f =>
      Form.prod (eq (app f o) y) (two q u f)
def overLocal (i o x h p : Form) :=
  labeled i o x h (lam (arr i x) fun u => app p (perLine i h u))
def global (i o x h t : Form) :=
  let b := arr i x
  let s := edges i x h
  let c := arr i b
  let r := lam c (bottom i o)
  let k := lam c fun z => app t (perSquare i h z)
  lam b fun u => lam (app s u) fun f => all c fun z =>
    all (eq u (app r z)) fun e => two k z (carry 0 b s u f (app r z) e)
def overGlobal (i o x h t : Form) := labeled i o x h (global i o x h t)
def along (i o p t d : Form) := all (sideType i o d) fun f =>
  arr (two p (bottom i o d) f) (two t d f)
def criterion (i o p t x h : Form) :=
  let a := overLocal i o x h p
  let b := overGlobal i o x h t
  arr (arr a (all (arr i (arr i x)) fun z => along i o p t (perSquare i h z)))
    (Canonical.equiv a b)

def op := Expr.two .app (evaluate (evaluate (evaluate GlobalHorn.theoremOp (I 0) (lo 0))
  (P 0) (T 0)) (LocalSelection.raw Selection.localProof) mereOp) restore
def spec := all (U 1) fun x => all (arr x (U 0)) (criterion I lo P T x)

theorem opTyped (Γ : Env) : Judges Γ op (spec 0) := by
  have a := ((GlobalHorn.ruleTyped Γ).app (.basic .interval)).app (.basic .lo)
  have v := (a.app (pTyped Γ)).app (testTyped Γ)
  exact ((v.app (localProp Γ)).app (mereTyped Γ)).app (repeatedTyped Γ)

end RSTT.FlatParameters.Derivation.Promotion.DiagramTest
