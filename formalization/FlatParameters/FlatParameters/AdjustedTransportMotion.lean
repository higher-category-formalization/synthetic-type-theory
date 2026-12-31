import FlatParameters.SquareTransport

/-! Comparison under equality of paths in a set with arbitrary identifications of the endpoints. -/
namespace RSTT.FlatParameters.Derivation.AdjustedTransport
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open TT.Form TT.Induction Disjunction
open RelativeGluing (arrow rows product slice specialize)
open GluingHorn (mapTo)
open Transport35.Square (horizontal diag)

namespace Motion

def lifts (i b e t a : Form) :=
  all (arr i t) fun l => arr (app a (app l b)) (app a (app l e))
def data (k : Disjunction.Binder)
    (c : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (U 0) fun t => k (Relative.isSet t) fun s =>
  k (arrow t) fun a => k (lifts i b e t a) fun w => k (arr i t) (c i b e t s a w)
def value (t a w e f g p z : Form) :=
  carry 0 t a (app f e) (two w f z) (app g e) p
def result (t b e a w f g : Form) :=
  all (eq (app f b) (app g b)) fun p => all (eq (app f e) (app g e)) fun q =>
    all (app a (app f b)) fun z =>
      eq (value t a w e f g q z) (two w g (carry 0 t a (app f b) z (app g b) p))
def rule := data all fun i b e t _ a w f =>
  all (arr i t) fun g => arr (eq f g) (result t b e a w f g)

def initial (t b e s a w f : Form) :=
  let u := app f b
  let v := app f e
  let c := eq u u
  let d := eq v v
  let goal := lam c fun p => lam d fun q => all (app a u) fun z =>
    eq (value t a w e f f q z) (two w f (carry 0 t a u z u p))
  lam c fun p => lam d fun q =>
    let r := lam (app a u) fun z => refl (two w f z)
    let h := carry 0 c (lam c fun l => two goal l (refl v)) (refl u) r p
      (four s u u (refl u) p)
    carry 0 d (app goal p) (refl v) h q (four s v v (refl v) q)

def proof := data lam fun i b e t s a w f =>
  let d := arr i t
  lam d fun g => lam (eq f g) fun h =>
    carry 0 d (lam d (result t b e a w f)) f (initial t b e s a w f) g h

theorem checked : Every .empty (proof 0) (rule 0) :=
  validate (by unfold accepts; decide +kernel)

end Motion
end RSTT.FlatParameters.Derivation.AdjustedTransport
