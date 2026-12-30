import FlatParameters.ShortPath

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Arrow
open Script Sorting

def squares (n : Nat) (b : Script → (Script → Script) → Script)
    (s : Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  b (U n) fun x => b (U n) fun y => b (U n) fun u => b (U n) fun v =>
  b (arr x y) fun f => b (arr u v) fun g => b (arr x u) fun h =>
  b (arr y v) (s x y u v f g h)
def commutes (x f g h j : Script) :=
  piT x fun z => path (app g (app h z)) (app j (app f z))
def reflectType (n : Nat) := squares n piT fun x y u v f g h j =>
  arr (commutes x f g h j) (arr (eqv x y f) (arr (eqv u v g)
    (arr (eqv y v j) (eqv x u h))))
def reflectBody (n : Nat) :=
  lam (deformType n) fun deform => lam (Factor.composeType n) fun compose =>
  lam (Limits.conclusion n) fun cancel => lam (Factor.Start.dropType n) fun drop =>
  squares n lam fun x y u v f g h j =>
    lam (commutes x f g h j) fun p => lam (eqv x y f) fun e =>
    lam (eqv u v g) fun k => lam (eqv y v j) fun w =>
    let a := app (bin (bin (bin compose x y) v f) j e) w
    let b := app (bin deform x (idF x)) (lam x refl)
    let c := bin (bin (bin cancel x x) v (idF x)) (Factor.twice x h g) (Factor.twice x f j)
    let d := app (bin c b a) p
    app (bin (bin (bin drop x u) v h) g k) d
def reflectInputs (n : Nat) := arr (deformType n) (arr (Factor.composeType n)
  (arr (Limits.conclusion n) (arr (Factor.Start.dropType n) (reflectType n))))
def sendType (n : Nat) := squares n piT fun x y u v f g h j =>
  arr (commutes x f g h j) (arr (eqv x y f) (arr (eqv u v g)
    (arr (eqv x u h) (eqv y v j))))
def sendBody (n : Nat) := lam (Factor.composeType n) fun compose =>
  lam (Limits.conclusion n) fun cancel =>
  squares n lam fun x y u v f g h j =>
    lam (commutes x f g h j) fun p => lam (eqv x y f) fun e =>
    lam (eqv u v g) fun k => lam (eqv x u h) fun w =>
    let a := app (bin (bin (bin compose x u) v h) g w) k
    let c := bin (bin (bin cancel x y) v f) j (Factor.twice x h g)
    let r := lam x fun z =>
      reversePath n v (app g (app h z)) (app j (app f z)) (app p z)
    app (bin c e a) r
def sendInputs (n : Nat) := arr (Factor.composeType n) (arr (Limits.conclusion n) (sendType n))
theorem reflectBodyTyped : Every .empty (reflectBody 0).read (reflectInputs 0).read :=
  verified (t := reflectBody 0) (a := reflectInputs 0) 80 (by unfold derivable; decide +kernel)

theorem sendBodyTyped : Every .empty (sendBody 0).read (sendInputs 0).read :=
  verified (t := sendBody 0) (a := sendInputs 0) 80 (by unfold derivable; decide +kernel)


def reflectStep := app (reflectBody 0) (deform 0)
def reflectOp := Expr.two .app (evaluate (shift 0 reflectStep.read) Factor.composite Limits.cancelOp)
  Factor.Start.drop
theorem reflectTyped (Γ : Env) : Judges Γ reflectOp (reflectType 0).read := by
  have l : Judges Γ (shift 0 reflectStep.read)
      ((Factor.composeType 0).read.fn ((Limits.conclusion 0).read.fn
        ((Factor.Start.dropType 0).read.fn (reflectType 0).read))) :=
    (reflectBodyTyped.app deformTyped).closed 0 Γ
  exact ((l.applyFn (Factor.compositeTyped Γ)).applyFn (Limits.cancelReady Γ)).applyFn
    (Factor.Start.dropTyped Γ)
def sendOp := evaluate (shift 0 (sendBody 0).read) Factor.composite Limits.cancelOp
theorem sendTyped (Γ : Env) : Judges Γ sendOp (sendType 0).read := by
  have l : Judges Γ (shift 0 (sendBody 0).read)
      ((Factor.composeType 0).read.fn ((Limits.conclusion 0).read.fn (sendType 0).read)) :=
    sendBodyTyped.closed 0 Γ
  exact (l.applyFn (Factor.compositeTyped Γ)).applyFn (Limits.cancelReady Γ)
end Arrow
end RSTT.FlatParameters.Derivation
