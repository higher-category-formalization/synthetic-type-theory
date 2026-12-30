import FlatParameters.GluingAssemble

/-! Decode a square of diagrams along each section of the base. The
universe of codes is allowed to be larger than the decoded fibers. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

def inputType (a x c : Form) := Form.sum (arr c x) fun _ => a
def secondAt (a u : Form) := lam a fun i => lam a fun j => snd (two u i j)
def codesAlong (t l r u f : Form) := lam t fun i =>
  app (fst (two u (app l i) (app r i))) (app f i)
def mapTo (t o m : Form) := lam t fun i => app o (app m i)
def typesAt (t l r o c u : Form) :=
  lam t fun i => lam c fun y => app o (app (fst (two u (app l i) (app r i))) y)
def simpleEach (x o s : Form) := all x fun i => app s (app o i)
def onAny (t x o h : Form) := all (arr t x) fun m => app h (mapTo t o m)
def dataOver (a b x o c : Form) := lam (inputType a x c) fun z =>
  glued c (lam c fun y => app o (app (fst z) y)) (eq (snd z) b)

def decoded (a t b l r g h x o : Form) := all (U 0) fun c => arr (app g c)
  (all (arr a (arr a (inputType a x c))) fun u =>
    app h (lam t fun i => app (dataOver a b x o c) (two u (app l i) (app r i))))

def instruction := triangleParams all fun a t b l r g s h =>
  arr (assembled a t b l r g s h)
    (all (U 1) fun x => all (arr x (U 0)) fun o =>
      arr (simpleEach x o s) (arr (onAny t x o h) (decoded a t b l r g h x o)))

def decode := triangleParams lam fun a t b l r g s h =>
  lam (assembled a t b l r g s h) fun k =>
  lam (U 1) fun x => lam (arr x (U 0)) fun o =>
  lam (simpleEach x o s) fun simp => lam (onAny t x o h) fun inner =>
  lam (U 0) fun c => lam (app g c) fun p =>
  lam (arr a (arr a (inputType a x c))) fun u =>
    let d := typesAt t l r o c u
    let e := lam (arr t c) fun f => lam t fun i => app simp (app (codesAlong t l r u f) i)
    let w := lam (arr t c) fun f => app inner (codesAlong t l r u f)
    six k c d (secondAt a u) p e w

theorem decodeChecked : Every .empty (decode 0) (instruction 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.GluingHorn
