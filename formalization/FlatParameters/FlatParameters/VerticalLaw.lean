import FlatParameters.MarkedReindex
import FlatParameters.ConstantLocal
import FlatParameters.GluingEndpoints

/-! A marked section over a vertical segment projects to a constant local edge. -/
namespace RSTT.FlatParameters.Derivation.VerticalTransport
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines markMap mapType select pullBack)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


def line (i b a c h : Form) := lam i fun j => glued a c h (eq j b)
def begin (b z : Form) := fst (app (snd z) (refl b))
def constantAt (i m c : Form) := all (arr i c) fun v => arr (two m (const i c) v)
  (all i fun j => all i fun k => eq (app v j) (app v k))
def readAt (b a c h v t : Form) := app (lam (glued a c h (eq t b)) fst) (app v t)
def readLine (i b a c h v : Form) := lam i (readAt b a c h v)
def kept (i b a c h m d : Form) := all (RelativeGluing.rows i d) fun v =>
  arr (two m d v) (two m (const i c) (readLine i b a c h v))
def inputs (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun i => bind i fun b => bind i fun e => bind (mapType i) fun m =>
  bind (U 0) fun a => bind (U 0) fun c => bind (arr a c) fun h =>
  let d := line i b a c h
  bind (constantAt i m c) fun stat => bind (GlueLift.select i b d (app m d)) fun s =>
  bind (kept i b a c h m d) (k i b e m a c h stat s)
def claim (b e a c h s : Form) :=
  all (glued a c h (eq b b)) fun z => eq (readAt b a c h (fst (app s z)) e) (app h (begin b z))
def lineType := inputs all fun _ b e _ a c h _ s _ => claim b e a c h s
def lineTerm := inputs lam fun i b e _ a c h stat s keep =>
  lam (glued a c h (eq b b)) fun z =>
    let t := app s z
    let v := fst t
    let p := four stat (readLine i b a c h v) (two keep v (snd (snd t))) e b
    let pr := lam (glued a c h (eq b b)) fst
    let q := ap pr (fst (snd t))
    let f := app (snd z) (refl b)
    let g := back 0 c (app h (fst f)) (fst z) (snd f)
    chain 0 c (readAt b a c h v e) (readAt b a c h v b) (app h (begin b z)) p
      (chain 0 c (readAt b a c h v b) (fst z) (app h (begin b z)) q g)

theorem lineChecked : Every .empty (lineTerm 0) (lineType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.VerticalTransport
