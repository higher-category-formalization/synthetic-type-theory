import FlatParameters.MatchingInversion

/-! Evaluation of markings along an equality of interval
coordinates. The proof works over any set with a chosen point. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def markersAt (i b p : Form) := all i fun x => arr (eq x b) (app p x)
def atBase (i b p : Form) := lam (markersAt i b p) fun h => two h b (refl b)
def markValue (i b p x : Form) := lam i fun y => lam (eq y b) fun q =>
  carry 0 i p b x y (back 0 i y b q)
def params (k : Disjunction.Binder) (body : Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k (Relative.isSet i) fun s =>
  k (arr i (U 0)) (body i b s)
def inject := lam GluingHorn.fe fun ext => lam Relative.identifyType fun see =>
  params lam fun i b s p =>
    let x := markersAt i b p
    let v := atBase i b p
    lam x fun f => lam x fun g => lam (eq (app v f) (app v g)) fun q =>
      let o := eq b b
      let c := app (six see o (two s b b) (const o (app p b)) (refl b) (app f b) (app g b)) q
      let d := lam i fun y => arr (eq y b) (app p y)
      let m := lam i fun y => eq (app f y) (app g y)
      let u := lam i fun y => lam (eq y b) fun r =>
        let z := carry 0 i m b c y (back 0 i y b r)
        ap (lam (arr (eq y b) (app p y)) fun h => app h r) (app (lam (eq (app f y) (app g y)) id) z)
      let l := lam i fun y =>
        five ext (eq y b) (const (eq y b) (app p y)) (app f y) (app g y) (app u y)
      five ext i d f g l
def injectType := params all fun i b _ p => separation (markersAt i b p) (atBase i b p)
def injectArgs := arr GluingHorn.fe (arr Relative.identifyType injectType)
theorem injectChecked : Every .empty (inject 0) (injectArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def injectOp := evaluate (inject 0) extProof.read Relative.identifyOp
theorem injectReady : Every .empty injectOp (injectType 0) :=
  (injectChecked.app GluingHorn.feTyped).app Relative.identifyReady

def basedTerm := lam equivalence fun k => lam injectType fun inj =>
  params lam fun i b s p =>
    let x := markersAt i b p
    let v := atBase i b p
    let y := app p b
    let l := lam y fun t => pair (Form.fiber x v t) (markValue i b p t) (refl t)
    five k x y v (four inj i b s p) l
def basedType := params all fun i b _ p =>
  isEquiv (markersAt i b p) (app p b) (atBase i b p)
def basedArgs := arr equivalence (arr injectType basedType)
theorem basedChecked : Every .empty (basedTerm 0) (basedArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def basedOp := evaluate (basedTerm 0) invOp injectOp
theorem basedTyped (Γ : Env) : Judges Γ basedOp (basedType 0) := by
  have h : Judges Γ (basedTerm 0) (basedArgs 0) := basedChecked.closed 0 Γ
  have k : Judges Γ injectOp (injectType 0) := injectReady.closed 0 Γ
  exact (h.app (invTyped Γ)).app k

end RSTT.FlatParameters.Derivation.Matching
