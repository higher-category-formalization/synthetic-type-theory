import FlatParameters.EdgeNested

/-! Retractions compose and pass to dependent products.
A pointwise retraction preserves restriction equivalences. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

def put (a b s r h : Form) := pair (retract a b) s
  (pair (Form.sum (arr b a) fun q => GluingHorn.triangles a q s) r h)
def relay := all (U 0) fun a => all (U 0) fun b => all (U 0) fun c =>
  arr (retract a b) (arr (retract b c) (retract a c))
def relayBody := lam (U 0) fun a => lam (U 0) fun b => lam (U 0) fun c =>
  lam (retract a b) fun d => lam (retract b c) fun f =>
    let s := fst d
    let r := fst (snd d)
    let t := fst f
    let q := fst (snd f)
    let h := lam a fun x =>
      let e := ap r (app (snd (snd f)) (app s x))
      chain 0 a (app r (app q (app t (app s x)))) (app r (app s x)) x e
        (app (snd (snd d)) x)
    put a c (lam a fun x => app t (app s x)) (lam c fun y => app r (app q y)) h

def each (i a b : Form) := all i fun x => retract (app a x) (app b x)
def product := all (U 0) fun i => all (arrow i) fun a => all (arrow i) fun b =>
  arr (each i a b) (retract (rows i a) (rows i b))
def productBody := lam GluingHorn.fe fun ext =>
  lam (U 0) fun i => lam (arrow i) fun a => lam (arrow i) fun b =>
  lam (each i a b) fun d =>
    let s := lam (rows i a) fun f => lam i fun x => app (fst (app d x)) (app f x)
    let t := lam (rows i b) fun f => lam i fun x => app (fst (snd (app d x))) (app f x)
    let h := lam (rows i a) fun f => five ext i a (app t (app s f)) f
      (lam i fun x => app (snd (snd (app d x))) (app f x))
    put (rows i a) (rows i b) s t h

def inherits (b r : Form) := all (arrow b) fun d => all (arrow b) fun e =>
  arr (each b d e) (arr (app r e) (app r d))
def inheritsBody := lam (atMaps MarkedRows.retracts) fun ret =>
  lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun j =>
  lam (arrow b) fun d => lam (arrow b) fun e => lam (each b d e) fun k =>
    let s := lam b fun i => fst (app k i)
    let t := lam b fun i => fst (snd (app k i))
    let h := lam b fun i => snd (snd (app k i))
    five (three ret a b j) e d s t h
theorem relayReady : Every .empty (relayBody 0) (relay 0) :=
  validate (by unfold accepts; decide +kernel)
theorem productChecked : Every .empty (productBody 0) (arr GluingHorn.fe product 0) :=
  validate (by unfold accepts; decide +kernel)
theorem inheritsChecked : Every .empty (inheritsBody 0)
    (arr (atMaps MarkedRows.retracts) (atMaps inherits) 0) :=
  validate (by unfold accepts; decide +kernel)
def productOp := Expr.two .app (productBody 0) extProof.read
theorem productReady : Every .empty productOp (product 0) :=
  productChecked.app GluingHorn.feTyped
def inheritsOp := Expr.two .app (inheritsBody 0) GluingHorn.rowOp
theorem inheritsTyped (Γ : Env) : Judges Γ inheritsOp (atMaps inherits 0) := by
  have e : Judges Γ (inheritsBody 0) (arr (atMaps MarkedRows.retracts) (atMaps inherits) 0) :=
    inheritsChecked.closed 0 Γ
  exact e.app (MarkedRows.retractsTyped Γ)

end RSTT.FlatParameters.Derivation.EdgeComposition
