import FlatParameters.HomEnds
import FlatParameters.RelativeInterval
import FlatParameters.TotalBox

/-! Endpoint comparison suffices for interval locality. Apply it to
the line j ↦ q(j ∧ i), retain both endpoint computations, and use
function extensionality to recover q from its value at zero. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000

namespace Nullity
open TT.Form TT.Induction Disjunction

def fe (n : Nat) := all (U 0) fun i => all (arr i (U n)) fun p =>
  let s := all i (app p)
  all s fun f => all s fun g => arr (Relative.links i f g) (eq f g)
def triangle (a g f : Form) := all a fun x => eq (app g (app f x)) x
def qi (n : Nat) := all (U n) fun a => all (U n) fun b =>
  all (arr a b) fun f => all (arr b a) fun g =>
    arr (triangle a g f) (arr (triangle b f g) (isEquiv a b f))
def compareAt (i b e x : Form) := all (arr i x) fun q => eq (app q b) (app q e)
def rule (n : Nat) := all (U 0) fun i => all i fun b => all i fun e =>
  all (Relative.Lattice.op i) fun m =>
  arr (Horn.lowerBound i b m) (arr (Relative.Lattice.topMeet i e m)
    (all (U n) fun x => arr (compareAt i b e x) (TT.localAt i x)))
def proof (n : Nat) := lam (fe n) fun ext => lam (qi n) fun inv =>
  lam (U 0) fun i => lam i fun b => lam i fun e =>
  lam (Relative.Lattice.op i) fun m =>
  lam (Horn.lowerBound i b m) fun lower => lam (Relative.Lattice.topMeet i e m) fun upper =>
  lam (U n) fun x => lam (compareAt i b e x) fun h =>
    let y := arr i x
    let f := lam x (const i)
    let g := lam y fun q => app q b
    let walk := fun q k =>
      let start := app q (two m b k)
      let stop := app q (two m e k)
      let p := back n x start (app q b) (ap q (app lower k))
      let u := app h (lam i fun j => app q (two m j k))
      chain n x (app q b) start (app q k) p
        (chain n x start stop (app q k) u (ap q (app upper k)))
    let recover := lam y fun q =>
      five ext i (const i x) (const i (app q b)) q (lam i (walk q))
    six inv x y f g (lam x refl) recover
def inputs (n : Nat) := arr (fe n) (arr (qi n) (rule n))
theorem checked0 : Every .empty (proof 0 0) (inputs 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem checked1 : Every .empty (proof 1 0) (inputs 1 0) :=
  validate (by unfold accepts; decide +kernel)
def core (n : Nat) :=
  evaluate (proof n 0) (if n = 0 then shift 0 extProof.read else GlobalChoice.enlarge)
    (qinvRule n).read
theorem coreTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges Γ (core n) (rule n 0) := by
  rcases hn with rfl | rfl
  · exact ((checked0.closed 0 Γ).app (functionExtensionality Γ 0)).app (qinv Γ 0)
  · exact ((checked1.closed 0 Γ).app (GlobalChoice.enlargeTyped Γ)).app (qinv Γ 1)

def op (n : Nat) := evaluate (evaluate (evaluate (core n) (.basic .interval)
  (.basic .lo)) (.basic .hi) (.basic .meet)) (.basic .botLe) Relative.Lattice.meetH

end Nullity

def localType (x : Expr) := invertible x x.power (TotalContraction.stable x)
theorem sub_localType (σ : Sub) (x : Expr) :
    sub σ (localType x) = localType (sub σ x) := by
  rw [localType,sub_invertible,Expr.power,sub_fn]
  rfl
theorem ruleTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges Γ (Nullity.op n) (.bind .pi (.univ n)
      ((ends (.var 0)).fn (localType (.var 0)))) :=
  ((((((Nullity.coreTyped Γ n hn).app (.basic .interval)).app (.basic .lo)).app
    (.basic .hi)).app (.basic .meet)).app (.basic .botLe)).app (Relative.Lattice.meetHTyped Γ)

theorem ofEnds {Γ : Env} {n : Nat} {x h : Expr} (hn : n = 0 ∨ n = 1)
    (hx : Judges Γ x (.univ n)) (hh : Judges Γ h (ends x)) :
    Judges Γ (evaluate (Nullity.op n) x h) (localType x) := by
  have t := (ruleTyped Γ n hn).app hx
  rw [← sub_replace,sub_fn,sub_ends,sub_localType] at t
  exact t.applyFn hh

end RSTT.FlatParameters.Derivation.HomLocality
