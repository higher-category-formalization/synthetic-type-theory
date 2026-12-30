import FlatParameters.SingletonMapFiber
import FlatParameters.FamilyIdentification

/-! Transport the preservation test along the equality of an arbitrary base line with its constant initial line. This needs only pointwise constancy of base lines. -/
namespace RSTT.FlatParameters.Derivation.SingletonMap
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Lines
open GlueLift (markMap atLines mapType)
open RelativeGluing (atEach)
def stationary (i b x : Form) :=
  all (arr i x) fun v => all i fun j => eq (app v b) (app v j)
def atLine (i m a d h v : Form) :=
  GlueLift.preserves i (mapTo i a v) (mapTo i h v)
    (app m (mapTo i a v)) (app m (mapTo i d v))
def parameters (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k (mapType i) fun m =>
  k (arr (U 0) (U 0)) fun s => k (arr (U 0) (U 0)) fun r => k (GlueLift.pred i) fun l =>
  k (VerticalTransport.stable i m s r) fun t => k (GlueLift.decode i b m l) (body i b m s r l t)
def assumptions (i b s r l x a d : Form) (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form) :=
  k (stationary i b x) fun p => k (atEach x s a) fun sa => k (atEach x r a) fun ra =>
  k (atEach x s d) fun sd => k (atEach x r d) fun rd =>
  k (atLines i x l d) (body p sa ra sd rd)
def claim (i b m s r l : Form) := RelativeGluing.graph 1 all fun x a d h =>
  assumptions i b s r l x a d all fun _ _ _ _ _ _ => markMap i m x a d h
def rule := parameters all fun i b m s r l _ _ => claim i b m s r l

def proof := lam Fiber.rule fun atFiber => lam (FamilyPaths.extensional 0) fun ext =>
  parameters lam fun i b m s r l stable get =>
  RelativeGluing.graph 1 lam fun x a d h => assumptions i b s r l x a d lam fun p sa ra sd rd w =>
  lam (arr i x) fun v =>
    let c := app v b
    let z := const i c
    let start := three stable (app a c) (app sa c) (app ra c)
    let finish := three stable (app d c) (app sd c) (app rd c)
    let lifts := two get (const i (app d c)) (app w z)
    let t := three (six atFiber i b m (app a c) (app d c) (app h c)) start finish lifts
    let eqn := five ext i (const i x) z v (app p v)
    carry 0 (arr i x) (lam (arr i x) (atLine i m a d h)) z t v eqn
def expected := arr Fiber.rule (arr (FamilyPaths.extensional 0) rule)
theorem proofChecked : Every .empty (proof 0) (expected 0) :=
  validate (by unfold accepts; decide +kernel)
def op := evaluate (proof 0) Fiber.op GlobalChoice.enlarge
theorem typed (Γ : Env) : Judges Γ op (rule 0) :=
  ((proofChecked.closed 0 Γ).app (Fiber.ready.closed 0 Γ)).app (GlobalChoice.enlargeTyped Γ)
end Lines

end RSTT.FlatParameters.Derivation.SingletonMap
