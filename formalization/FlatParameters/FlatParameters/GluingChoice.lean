import FlatParameters.GluingCone

/-! Given a comparison type W mapping to P ∨ Q and a W-local target,
glue two families of points. The operation agrees on Q and has a
normalization law when the right family is constant. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

def frame (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun p => bind (U 0) fun q => bind (mere p) fun hp => bind (mere q) fun hq =>
  bind (U 0) fun w => bind (arr w (either p q)) fun u => bind (U 0) fun a =>
  bind (TT.localAt w a) (body p q hp hq w u a)

def vertex (m p q hp hq u a f g r j : Form) :=
  four (five m p q hp hq (app u j)) a f g r

def selectAt (m p q hp hq w u a h f g r : Form) :=
  chosen h (lam w fun j => fst (vertex m p q hp hq u a f g r j))

def selection := lam Seam.logical fun m =>
  frame lam fun p q hp hq w u a h =>
  lam (arr p a) fun f => lam (arr q a) fun g => lam (agree p q f g) (selectAt m p q hp hq w u a h f g)

def method :=
  frame all fun p q _ _ _ _ a _ =>
  all (arr p a) fun f => all (arr q a) fun g => arr (agree p q f g) a

theorem selectionChecked : Every .empty (selection 0) (arr Seam.logical method 0) :=
  validate (by unfold accepts; decide +kernel)

def invoke (k p q hp hq w u a h f g r : Form) :=
  five (six k p q hp hq w u) a h f g r

def atRight (k : Form) :=
  frame all fun p q hp hq w u a h =>
  all (arr p a) fun f => all (arr q a) fun g => all (agree p q f g) fun r =>
  all q fun y => eq (invoke k p q hp hq w u a h f g r) (app g y)

def atConst (k : Form) :=
  frame all fun p q hp hq w u a h =>
  all (arr p a) fun f => all a fun x => all (towards p f x) fun r =>
    eq (invoke k p q hp hq w u a h f (const q x) (common p q r)) x

def right := lam recoverType fun e => lam Seam.logical fun m =>
  frame lam fun p q hp hq w u a h =>
  lam (arr p a) fun f => lam (arr q a) fun g => lam (agree p q f g) fun r =>
  lam q fun y =>
    let c := vertex m p q hp hq u a f g r
    let t := lam w fun j => fst (c j)
    let l := lam w fun j => app (fst (snd (snd (c j)))) y
    six e w a h t (app g y) l

def rightType :=
  all Seam.logical fun m => frame all fun p q hp hq w u a h =>
  all (arr p a) fun f => all (arr q a) fun g => all (agree p q f g) fun r =>
  all q fun y => eq (selectAt m p q hp hq w u a h f g r) (app g y)

theorem rightChecked : Every .empty (right 0) (arr recoverType rightType 0) :=
  validate (by unfold accepts; decide +kernel)

def normalize := lam recoverType fun e => lam normType fun n => lam Seam.logical fun m =>
  frame lam fun p q hp hq w u a h =>
  lam (arr p a) fun f => lam a fun x => lam (towards p f x) fun r =>
    let c := vertex m p q hp hq u a f (const q x) (common p q r)
    let t := lam w fun j => fst (c j)
    let l := lam w fun j => four (six n p q hp hq (app u j) a) f x r (c j)
    six e w a h t x l

def normalizeType :=
  all Seam.logical fun m => frame all fun p q hp hq w u a h =>
  all (arr p a) fun f => all a fun x => all (towards p f x) fun r =>
    eq (selectAt m p q hp hq w u a h f (const q x) (common p q r)) x

theorem normalizeChecked : Every .empty (normalize 0) (arr recoverType (arr normType normalizeType) 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.GluingHorn
