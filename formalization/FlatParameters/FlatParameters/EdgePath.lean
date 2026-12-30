import FlatParameters.EdgeRead

/-! Identify the two paths at the common vertex by evaluation of dependent function extensionality. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

namespace Outer
open ShortEdges (Frame applyFrame)
open Promotion

open Matching (model self fam sec liftPathType transportType moving destination endpoint transportBody)
open ShortEdges (actual)
def pack (k : Form) (d : Frame) (r a x t : Form) :=
  let u := eq (app (d.first t) d.b) (app (edge d x) d.b)
  lam u fun e => pair (pointed d a x) (destination d t r)
    (moving k d r (edge d a) (edge d x) t e)
def initialBody (d : Frame) (r a x : Form) :=
  lam liftPathType fun use => lam transportType fun k => lam (side d a x) fun z =>
    let t := fst z
    let e := six use d.i d.b (edge d a) (d.first t) (edge d x) (snd z)
    two e (pointed d a x) (pack k d r a x t)
def initialRaw (d : Frame) (r a x : Form) :=
  arr liftPathType (all transportType fun k => all (side d a x) fun z =>
    let t := fst z
    let l := two (Relative.pointwise d.i (edge d a) (d.first t) (edge d x)) (snd z) d.b
    let m := ap (endpoint d (edge d a)) (snd z)
    eq (app (pack k d r a x t) l) (app (pack k d r a x t) m))
def initialHere := initialBody actual same A X 2
def rawHere := initialRaw actual same A X 2
theorem initialChecked (Γ : Env) : Judges (env Γ) initialHere rawHere :=
  checkedHere (x:=initialBody model self fam sec 8)
    (t:=initialRaw model self fam sec 8) Γ (by unfold valid; decide +kernel)
def initialOp := evaluate initialHere (Matching.liftPathOp 0) (transportBody 0)
def initialResult := Matching.plug (Matching.plug rawHere (Matching.liftPathOp 0)) (transportBody 0)
def commutes := Expr.bind .pi D
  (.two .ident (.two .app (q.wk 0) (.two .app (u.wk 0) (.var 0))) (.two .app (p.wk 0) (.var 0)))
theorem initialReady (Γ : Env) : Judges (env Γ) initialOp initialResult :=
  ((initialChecked Γ).app (Matching.liftPathReady.closed 0 (env Γ))).app
    (Matching.transportChecked.closed 0 (env Γ))
theorem initialBeta : Conv initialResult commutes :=
  ((conversion _ _ 90).get (by decide +kernel)).down

end Outer

end RSTT.FlatParameters.Derivation.EdgeComposition
