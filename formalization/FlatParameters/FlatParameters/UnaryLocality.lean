import FlatParameters.UnarySimplex

/-! For a simplicial target, restricting from the square to the
comparison predicate is an equivalence of ordinary function types. -/
namespace RSTT.FlatParameters.Probes.Comparison
open TT TT.Form TT.Induction Derivation Derivation.Disjunction Derivation.Horn
  Derivation.GluingHorn
set_option maxRecDepth 28000
set_option maxHeartbeats 5200000

section
open Derivation.Script
def etaRule := Script.piT (Script.U 0) fun a => piT (Script.arr a (Script.U 0)) fun p =>
  let d := sig a (Script.app p)
  piT d fun z => path (Script.pair d (Script.fst z) (Script.snd z)) z
def etaTerm := Script.lam (Script.U 0) fun a => Script.lam (Script.arr a (Script.U 0)) fun p =>
  let d := sig a (Script.app p)
  Script.lam d fun z => Script.split z
    (Script.lam d fun w => path (Script.pair d (Script.fst w) (Script.snd w)) w)
    (Script.lam a fun x => Script.lam (Script.app p x) fun y => Script.refl (Script.pair d x y))
theorem etaTyped : Every .empty etaTerm.read etaRule.read :=
  verified (t := etaTerm) (a := etaRule) 90 (by unfold derivable; decide +kernel)
end

def etaType := all (U 0) fun a => all (arr a (U 0)) fun p =>
  let d := Form.sum a (app p)
  all d fun z => eq (pair d (fst z) (snd z)) z

def projectionF (a m : Form) := lam (domain a m) fst
def incl (a m d : Form) := lam (arr (pairs a) d) fun f => compose (domain a m) f (projectionF a m)
def betaAt (a m g x : Form) :=
  lam (test m x) fun w => app g (pair (domain a m) x w)
def extend (a m d h : Form) := lam (arr (domain a m) d) fun g =>
  lam (pairs a) fun x => GluingHorn.chosen (two h (fst x) (snd x)) (betaAt a m g x)
def quasi := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun f =>
  all (arr b a) fun g => arr (GluingHorn.triangles a g f)
    (arr (GluingHorn.triangles b f g) (isEquiv a b f))

def localRule := all (U 0) fun a => all (op a) fun m => all (U 0) fun d =>
  arr (simple a m d) (TT.restrictAt (domain a m) (pairs a) (projectionF a m) d)

def localTerm := lam quasi fun inv => lam fe fun ext => lam recoverType fun get =>
  lam etaType fun eta => lam (U 0) fun a => lam (op a) fun m =>
  lam (U 0) fun d => lam (simple a m d) fun h =>
    let b := pairs a
    let v := domain a m
    let i := incl a m d
    let j := extend a m d h
    let left := lam (arr b d) fun f =>
      five ext b (const b d) (app j (app i f)) f (lam b fun x =>
        six get (test m x) d (two h (fst x) (snd x)) (betaAt a m (app i f) x)
          (app f x) (lam (test m x) fun _ => refl (app f x)))
    let right := lam (arr v d) fun g =>
      five ext v (const v d) (app i (app j g)) g (lam v fun z =>
        let w := test m (fst z)
        let u := betaAt a m g (fst z)
        let y := two h (fst (fst z)) (snd (fst z))
        let t := lam (arr w d) fun f => app f (snd z)
        let p := ap t (snd (fst (app y u)))
        let q := ap g (three eta b (lam b (test m)) z)
        chain 0 d (app (app j g) (fst z)) (app u (snd z)) (app g z) p q)
    six inv (arr b d) (arr v d) i j left right

def localInputs := arr quasi (arr fe (arr recoverType (arr etaType localRule)))
theorem localChecked : Every .empty (localTerm 0) (localInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def B := pairs I 0
def π := projectionF I meet 0
def simpAt (d : Expr) := Expr.subst 0 d (TT.simplicial (free 0) 1)
def restrict (a b m d : Expr) := invertible (b.fn d) (a.fn d) (pre a b d m)

theorem sub_restrict (e : Sub) (a b m d : Expr) :
    sub e (restrict a b m d) = restrict (sub e a) (sub e b) (sub e m) (sub e d) := by
  simp only [restrict,sub_invertible,sub_pre,sub_fn]

theorem BTyped (Γ : Env) : Judges Γ B (.univ 0) := closed (TT.checked 80 rfl) Γ
theorem projectionTyped (Γ : Env) : Judges Γ π (V.fn B) := closed (TT.checked 100 rfl) Γ

def inferLocal := evaluate
  (evaluate (evaluate (localTerm 0) (qinvRule 0).read extProof.read) recoverOp etaTerm.read)
  (I 0) (meet 0)

theorem localTyped {Γ : Env} {d h : Expr} (hd : Judges Γ d (.univ 0))
    (hh : Judges Γ h (simpAt d)) :
    Judges Γ (evaluate inferLocal d h) (restrict V B π d) := by
  have f : Judges Γ (localTerm 0) (localInputs 0) := localChecked.closed 0 Γ
  have t := (((f.app (qinv Γ 0)).app (feTyped.closed 0 Γ)).app (recoverTyped.closed 0 Γ)).app
    (etaTyped.closed 0 Γ)
  have u : Judges Γ inferLocal (.bind .pi (.univ 0)
      ((TT.simplicial (free 0) 1).fn (restrict V B π (.var 0)))) :=
    (t.app (.basic .interval)).app (.basic .meet)
  have z := u.app hd
  rw [← sub_replace,sub_fn,sub_restrict,constSub _ (VTyped .empty),constSub _ (BTyped .empty),
    constSub _ (projectionTyped .empty),sub_replace] at z
  exact z.applyFn hh

end RSTT.FlatParameters.Probes.Comparison
