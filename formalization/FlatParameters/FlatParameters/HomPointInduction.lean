import FlatParameters.HomDifference

/-! Induction on a homotopy with either endpoint free, including a
small parameter and a large codomain. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Induct

def motive (n : Nat) (i t : Form) :=
  all (arr i t) fun f => all (arr i t) fun g => arr (Relative.links i f g) (U n)
def baseCase (i t m : Form) := all (arr i t) fun f => three m f f (Relative.pointed i f)
def points (n : Nat) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun i => bind (U n) fun t => bind (motive n i t) fun m =>
  bind (baseCase i t m) fun v => bind (arr i t) fun f => bind (arr i t) (body i t m v f)

def linkType (n : Nat) := points n all fun i t m _ f g =>
  all (eq f g) fun p => three m f g (app (pointwise n i (const i t) f g) p)
def linkBody (n : Nat) := points n lam fun i t m v f g =>
  lam (eq f g) fun p =>
    let s := arr i t
    let d := lam s fun w => lam (eq f w) fun r =>
      three m f w (app (pointwise n i (const i t) f w) r)
    induction n s f d (app v f) g p
theorem linkChecked0 : Every .empty (linkBody 0 0) (linkType 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem linkChecked1 : Every .empty (linkBody 1 0) (linkType 1 0) :=
  validate (by unfold accepts; decide +kernel)

def inductionType (n : Nat) := points n all fun i _ m _ f g =>
  all (Relative.links i f g) (three m f g)
def extend (n : Nat) := lam (strong n) fun u => lam (descent n) fun d =>
  lam (linkType n) fun h =>
  points n lam fun i t m v f g =>
    let p := const i t
    six d (eq f g) (Relative.links i f g) (pointwise n i p f g)
      (four u i p f g) (two m f g) (six h i t m v f g)
def extendArgs (n : Nat) := arr (strong n) (arr (descent n) (arr (linkType n) (inductionType n)))
theorem extendChecked0 : Every .empty (extend 0 0) (extendArgs 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem extendChecked1 : Every .empty (extend 1 0) (extendArgs 1 0) :=
  validate (by unfold accepts; decide +kernel)

def mixed (n : Nat) := if n = 0 then strongProof.read else Large.strongOp
def step (n : Nat) := Expr.two .app (evaluate (extend n 0) (mixed n) (shift n (Seam.descent 0)))
  (linkBody n 0)
theorem stepTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges Γ (step n) (inductionType n 0) := by
  have l : Judges Γ (linkBody n 0) (linkType n 0) := by
    rcases hn with rfl | rfl
    · exact linkChecked0.closed 0 Γ
    · exact linkChecked1.closed 0 Γ
  have h : Judges Γ (extend n 0) (extendArgs n 0) := by
    rcases hn with rfl | rfl
    · exact extendChecked0.closed 0 Γ
    · exact extendChecked1.closed 0 Γ
  have s : Judges Γ (mixed n) (strong n 0) := by
    rcases hn with rfl | rfl
    · exact Relative.strongChecked.closed 0 Γ
    · exact Large.strongTyped Γ
  exact ((h.app s).app (Seam.descentChecked.closed n Γ)).app l

end Induct
end RSTT.FlatParameters.Derivation.HomLocality
