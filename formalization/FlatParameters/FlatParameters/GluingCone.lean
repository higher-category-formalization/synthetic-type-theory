import FlatParameters.DisjunctionCone
import FlatParameters.LocalFunctions

/-! When the second leg of a cone is constant and the comparison
path is independent of its argument, the cone center computes to
that value on the entire disjunction. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def common (p q r : Form) := lam p fun i => const q (app r i)
def towards (p f x : Form) := all p fun i => eq (app f i) x

def normArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun p => bind (U 0) fun q => bind (mere p) fun hp => bind (mere q) fun hq =>
  bind (either p q) fun w => bind (U 0) fun a => bind (arr p a) fun f => bind a fun x =>
  bind (towards p f x) fun r =>
  bind (Seam.pointed p q a f (const q x) (common p q r)) (body p q hp hq w a f x r)

def normTerm := lam (logicalType 0) fun elim =>
  normArgs lam fun p q hp hq w a f x r c =>
    let v := fst c
    let l := lam p fun i =>
      chain 0 a v (app f i) x (app (fst (snd c)) i) (app r i)
    let k := fst (snd (snd c))
    let s := snd (snd (snd c))
    app (fst (four (four elim p q hp hq) (eq v x) l k s)) w

def normType := normArgs all fun _ _ _ _ _ _ _ x _ c => eq (fst c) x

theorem normChecked : Every .empty (normTerm 0) (arr (logicalType 0) normType 0) :=
  validate (by unfold accepts; decide +kernel)

def normOp := Expr.two .app (normTerm 0) (eliminate 0)
theorem normTyped (Γ : Env) : Judges Γ normOp (normType 0) := by
  have e : Judges Γ (normTerm 0) (arr (logicalType 0) normType 0) := normChecked.closed 0 Γ
  exact e.app (eliminateTyped Γ 0)

def fe := all (U 0) fun t => all (arr t (U 0)) fun b =>
  let s := all t (app b)
  all s fun f => all s fun g => arr (all t fun i => eq (app f i) (app g i)) (eq f g)

theorem feTyped : Every .empty extProof.read (fe 0) := funext

def chosen (h v : Form) := fst (fst (app h v))

def recoverType := all (U 0) fun w => all (U 0) fun a => all (TT.localAt w a) fun h =>
  all (arr w a) fun v => all a fun x => arr (towards w v x) (eq (chosen h v) x)

def recover := lam fe fun ext => lam (U 0) fun w => lam (U 0) fun a =>
  lam (TT.localAt w a) fun h => lam (arr w a) fun v => lam a fun x =>
  lam (towards w v x) fun k =>
    let f := lam a (const w)
    let b := Form.fiber a f v
    let t := lam w fun i => back 0 a (app v i) x (app k i)
    let c := five ext w (const w a) (app f x) v t
    ap (lam b fst) (app (snd (app h v)) (pair b x c))

theorem recoverChecked : Every .empty (recover 0) (arr fe recoverType 0) :=
  validate (by unfold accepts; decide +kernel)

def recoverOp := Expr.two .app (recover 0) extProof.read
theorem recoverTyped : Every .empty recoverOp (recoverType 0) := recoverChecked.app feTyped

end RSTT.FlatParameters.Derivation.GluingHorn
