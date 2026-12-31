import FlatParameters.HomCrossing

/-! The diagonal connects both endpoint arrows in their original
dependent sums. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Square

def packType (n : Nat) := all (U n) fun s => all (arr s (U n)) fun p => all (arr s (U n)) fun q =>
  let d := Form.sum s fun x => Form.prod (app p x) (app q x)
  all d fun z => eq (pair d (fst z)
    (pair (Form.prod (app p (fst z)) (app q (fst z))) (fst (snd z)) (snd (snd z)))) z

def restoreType (n : Nat) := args n all fun i b e _ _ _ t _ _ a d z =>
  all i fun j => eq (expanded i b e t a d z j) (app z j)
def restore (n : Nat) := lam (packType n) fun k =>
  args n lam fun i b e _ _ _ t _ _ a d z => lam i fun j =>
    let s := arr i t
    four k s (lam s fun f => eq (app f b) a) (lam s fun f => eq (app f e) d) (app z j)
def restoreArgs (n : Nat) := arr (packType n) (restoreType n)
theorem restoreChecked0 : Every .empty (restore 0 0) (restoreArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem restoreChecked1 : Every .empty (restore 1 0) (restoreArgs 1 0) :=
  validate (by unfold accepts; decide +kernel)

def move (n : Nat) := args n all fun _ b e _ _ _ _ _ _ _ _ z =>
  eq (app z b) (app z e)
def path (n : Nat) := lam (restoreType n) fun eta => lam (result n false) fun l =>
  lam (result n true) fun r => lam (crossType n false) fun lower => lam (crossType n true) fun upper =>
  args n lam fun i b e m s v t codes seg a d z =>
    let atInputs := fun h => six (six h i b e m s v) t codes seg a d z
    let w := Edge.space i b e t a d
    let q := middle i b e t a d z
    let toMiddle := fun j side h =>
      let x := expanded i b e t a d z j
      let p := app (atInputs eta) j
      chain n w (app z j) x q (back n w x (app z j) p) (app (atInputs h) (atInputs side))
    chain n w (app z b) q (app z e) (toMiddle b l lower)
      (back n w (app z e) q (toMiddle e r upper))
def pathArgs (n : Nat) := arr (restoreType n) (arr (result n false) (arr (result n true)
  (arr (crossType n false) (arr (crossType n true) (move n)))))

theorem pathChecked0 : Every .empty (path 0 0) (pathArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem pathChecked1 : Every .empty (path 1 0) (pathArgs 1 0) :=
  validate (by unfold accepts; decide +kernel)

def restoreOp (n : Nat) := Expr.two .app (restore n 0) (shift n (Edge.repack 0).read)
def moveOp (n : Nat) :=
  evaluate (evaluate (.two .app (path n 0) (restoreOp n))
    (compareOp n false) (compareOp n true)) (crossOp n false) (crossOp n true)
theorem restoreTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges Γ (restoreOp n) (restoreType n 0) := by
  have k : Judges Γ (restore n 0) ((packType n 0).fn (restoreType n 0)) := by
    rcases hn with rfl | rfl
    · exact restoreChecked0.closed 0 Γ
    · exact restoreChecked1.closed 0 Γ
  exact k.applyFn (Edge.repackChecked.closed n Γ)
theorem moveTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges Γ (moveOp n) (move n 0) := by
  have k : Judges Γ (path n 0) ((restoreType n 0).fn ((result n false 0).fn ((result n true 0).fn
      ((crossType n false 0).fn ((crossType n true 0).fn (move n 0)))))) := by
    rcases hn with rfl | rfl
    · exact pathChecked0.closed 0 Γ
    · exact pathChecked1.closed 0 Γ
  have u := k.applyFn (restoreTyped Γ n hn)
  have v := (u.applyFn (typed Γ n hn false)).applyFn (typed Γ n hn true)
  exact (v.applyFn (crossTyped Γ n hn false)).applyFn (crossTyped Γ n hn true)

end Square
end RSTT.FlatParameters.Derivation.HomLocality
