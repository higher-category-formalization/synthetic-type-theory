import FlatParameters.PromotionSubtype

/-! A quasi-inverse only on specified boundaries suffices to contract the corresponding fibers. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Restricted
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

def sectionOn (b r d f : Script) :=
  piT b fun y => arr (app d y) (path (app r (app f y)) y)
def recover (t r d f : Script) :=
  piT t fun x => arr (app d (app r x)) (path (app f (app r x)) x)
def data (n : Nat) (bind : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun t => bind (U n) fun b => bind (arr t b) fun r =>
  bind (arr b (U n)) fun d => bind (mereOver b d) fun h =>
  bind (arr b t) fun f => bind (sectionOn b r d f) fun l => bind (recover t r d f) (k t b r d h f l)

def inverse (n : Nat) (t b r d f l : Script) :=
  lam (Vertical.full b d) fun z =>
    let y := fst z
    let x := app f y
    let p := reversePath n b (app r x) y (bin l y (snd z))
    pair (Vertical.along t b r d) x (transport n b d y (snd z) (app r x) p)

def conclusion (n : Nat) := data n piT fun t b r d _ _ _ _ =>
  eqv (Vertical.along t b r d) (Vertical.full b d) (Vertical.project t b r d)

def covered (n : Nat) := lam (qinvType n) fun q => lam (extType n) fun ext =>
  data n lam fun t b r d h f l k =>
    let a := Vertical.along t b r d
    let c := Vertical.full b d
    let g := Vertical.project t b r d
    let w := inverse n t b r d f l
    let s := lam t fun x => app d (app r x)
    let u := bin ext t s
    let v := bin ext b d
    let src := lam a fun z =>
      bin (bin u (lam t fun x => app h (app r x)) (app w (app g z))) z (bin k (fst z) (snd z))
    let tgt := lam c fun z =>
      bin (bin v h (app g (app w z))) z (bin l (fst z) (snd z))
    bin (bin (bin q a c) g w) src tgt

def coveredArgs (n : Nat) := arr (qinvType n) (arr (extType n) (conclusion n))

theorem coveredTyped : Every .empty (covered 0).read (coveredArgs 0).read :=
  verified (t := covered 0) (a := coveredArgs 0) 95 (by unfold derivable; decide +kernel)

def coveredOp := evaluate (covered 0).read (qinvRule 0).read lift.read
theorem coveredReady (Γ : Env) : Judges Γ coveredOp (conclusion 0).read := by
  have v : Judges Γ (covered 0).read (coveredArgs 0).read := coveredTyped.closed 0 Γ
  exact (v.app (qinv Γ 0)).app (liftReady.closed 0 Γ)

end RSTT.FlatParameters.Derivation.Promotion.Restricted
