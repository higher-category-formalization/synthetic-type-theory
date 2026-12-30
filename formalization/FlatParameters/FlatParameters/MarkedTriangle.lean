import FlatParameters.GlueLiftIdentity

namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows slice orth arrow)
open GluingHorn (chosen)
set_option maxRecDepth 25000
set_option maxHeartbeats 5900000

def withEquiv (k : Disjunction.Binder) (body : Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun a => k (U 0) fun b => k (arr a b) fun j =>
  k (arrow b) fun d => k (orth a b j d) (body a b j d)
def forward := withEquiv all fun a b j d e => all (rows b d) fun f => all b fun x =>
  eq (app (chosen e (slice a j f)) x) (app f x)
def backward := withEquiv all fun a _ j d e => all (rows a (slice a j d)) fun f => all a fun x =>
  eq (app (chosen e f) (app j x)) (app f x)
def forthBody := withEquiv lam fun a b j d e => lam (rows b d) fun f => lam b fun x =>
  let g := lam (rows b d) (slice a j)
  let y := app g f
  let v := Form.fiber (rows b d) g y
  let l := ap (lam v fst) (app (snd (app e y)) (pair v f (refl y)))
  ap (lam (rows b d) fun u => app u x) l
def backBody := withEquiv lam fun a _ j d e => lam (rows a (slice a j d)) fun f => lam a fun x =>
  ap (lam (rows a (slice a j d)) fun u => app u x) (snd (fst (app e f)))
theorem forthChecked : Every .empty (forthBody 0) (forward 0) :=
  validate (by unfold accepts; decide +kernel)
theorem backChecked : Every .empty (backBody 0) (backward 0) :=
  validate (by unfold accepts; decide +kernel)
end RSTT.FlatParameters.Derivation.MarkedRows
