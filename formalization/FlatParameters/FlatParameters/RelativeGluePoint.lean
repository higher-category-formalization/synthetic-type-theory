import FlatParameters.RelativeGlueRows

/-! Locality of the fibers of an arbitrary map, and of the
directed gluing. No point of the locality test is needed. -/
namespace RSTT.FlatParameters.Derivation.RelativeGluing
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 22000
set_option maxHeartbeats 4100000

def localSum := all (U 0) fun t => all (U 0) fun a => all (arr a (U 0)) fun p =>
  arr (TT.localAt t a) (arr (all a fun x => TT.localAt t (app p x))
    (TT.localAt t (Form.sum a (app p))))
def localArrow := all (U 0) fun t => all (U 0) fun a => all (arr a (U 0)) fun p =>
  arr (all a fun x => TT.localAt t (app p x)) (TT.localAt t (all a (app p)))
def localPath := all (U 0) fun t => all (U 0) fun a => arr (TT.localAt t a)
  (all a fun x => all a fun y => TT.localAt t (eq x y))

def glued (f g h w : Form) := Form.sum g fun y => arr w (Form.fiber f h y)

def localFiber := all (U 0) fun t => all (U 0) fun f => all (U 0) fun g => all (arr f g) fun h =>
  arr (TT.localAt t f) (arr (TT.localAt t g) (all g fun y => TT.localAt t (Form.fiber f h y)))
def localFiberBody := lam localSum fun pairs => lam localPath fun paths =>
  lam (U 0) fun t => lam (U 0) fun f => lam (U 0) fun g => lam (arr f g) fun h =>
  lam (TT.localAt t f) fun u => lam (TT.localAt t g) fun v => lam g fun y =>
    let p := lam f fun x => eq (app h x) y
    five pairs t f p u (lam f fun x => five paths t g v (app h x) y)
def localGlued := all (U 0) fun t => all (U 0) fun f => all (U 0) fun g => all (arr f g) fun h =>
  arr (TT.localAt t f) (arr (TT.localAt t g) (all (U 0) fun w => TT.localAt t (glued f g h w)))
def localGluedBody := lam localSum fun pairs => lam localArrow fun funcs => lam localFiber fun fib =>
  lam (U 0) fun t => lam (U 0) fun f => lam (U 0) fun g => lam (arr f g) fun h =>
  lam (TT.localAt t f) fun u => lam (TT.localAt t g) fun v => lam (U 0) fun w =>
    let p := lam g fun y => arr w (Form.fiber f h y)
    let k := lam g fun y =>
      four funcs t w (const w (Form.fiber f h y)) (const w (app (six fib t f g h u v) y))
    five pairs t g p v k

theorem localFiberChecked : Every .empty (localFiberBody 0)
    (arr localSum (arr localPath localFiber) 0) :=
  validate (by unfold accepts; decide +kernel)
theorem localGluedChecked : Every .empty (localGluedBody 0)
    (arr localSum (arr localArrow (arr localFiber localGlued)) 0) :=
  validate (by unfold accepts; decide +kernel)

def atFiber := evaluate (localFiberBody 0) LocalFamilies.sigmaProof localIdOp
def atGlued := Expr.two .app (evaluate (localGluedBody 0) LocalFamilies.sigmaProof
  LocalFamilies.piProof) atFiber

theorem atFiberTyped (Γ : Env) : Judges Γ atFiber (localFiber 0) := by
  have p : Judges Γ (localFiberBody 0) (arr localSum (arr localPath localFiber) 0) :=
    localFiberChecked.closed 0 Γ
  have e : Judges Γ localIdOp (localPath 0) := localIdTyped.closed 0 Γ
  exact (p.app (LocalFamilies.sigmaTyped Γ)).app e

theorem atGluedTyped (Γ : Env) : Judges Γ atGlued (localGlued 0) := by
  have p : Judges Γ (localGluedBody 0)
      (arr localSum (arr localArrow (arr localFiber localGlued)) 0) :=
    localGluedChecked.closed 0 Γ
  exact ((p.app (LocalFamilies.sigmaTyped Γ)).app (LocalFamilies.piTyped Γ)).app (atFiberTyped Γ)

end RSTT.FlatParameters.Derivation.RelativeGluing
