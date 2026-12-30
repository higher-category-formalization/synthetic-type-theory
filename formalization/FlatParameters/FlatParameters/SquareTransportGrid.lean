import FlatParameters.Transport35Faces

/-! Sweeping a chosen bottom lift and comparing to the chosen diagonal lift. -/
namespace RSTT.FlatParameters.Derivation.SquareTransport
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open TT.Form TT.Induction Disjunction
open RelativeGluing (arrow rows product slice specialize)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P pTyped)
open GlueLift (marks select unique mapType)
open Transport35.Square (horizontal diag sweep triangles grid picked)
open Transport35.Faces (condition)

namespace Grid
def value (e h x : Form) := app (fst (app h x)) e
def mark (i b m d : Form) := GlueLift.select i b d (app m d)
def un (i b m d : Form) := unique i b d (app m d)
def outcome (b e d f g h : Form) :=
  all (two d b b) fun x => eq (value e g x) (value e (app h e) (value e f x))

def data (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (mapType i) fun m =>
    k (arr i (arrow i)) fun d =>
    k (Transport35.Square.triangles i b e m d) fun z =>
    k (mark i b m (horizontal i d b)) fun f =>
    k (mark i b m (diag i d)) fun g =>
    k (picked i b m d) (body i b e m d z f g)

def rule := data all fun i b e m d _ f g h =>
  arr (un i b m (diag i d)) (outcome b e d f g h)

def proof := lam GluingHorn.fe fun ext => data lam fun i b e m d z f g h =>
  let a := horizontal i d b
  let l := diag i d
  lam (un i b m l) fun compare =>
  lam (two d b b) fun x =>
    let t := fst (app f x)
    let v := sweep i h t
    let s := horizontal i v b
    let path := five ext i a s t (lam i fun j => fst (snd (two h j (app t j))))
    let start := carry 0 (rows i a) (app m a) t (snd (snd (app f x))) s
      (back 0 (rows i a) s t path)
    let side := snd (snd (two h e (app t e)))
    let diagonal := two (fst (app z v)) start side
    let y := app t b
    let p := chain 0 (app a b) (two v b b) y x (fst (snd (two h b y))) (fst (snd (app f x)))
    let target := marks i b l (app m l) x
    let w := diag i v
    let evidence := Form.prod (eq (app w b) x) (two m l w)
    let alternative := pair target w (pair evidence p diagonal)
    ap (lam target fun r => app (fst r) e) (three compare x (app g x) alternative)

theorem checked : Every .empty (proof 0) (arr GluingHorn.fe rule 0) :=
  validate (by unfold accepts; decide +kernel)
def op := Expr.two .app (proof 0) extProof.read
theorem ready : Every .empty op (rule 0) := checked.app GluingHorn.feTyped
end Grid
end RSTT.FlatParameters.Derivation.SquareTransport
