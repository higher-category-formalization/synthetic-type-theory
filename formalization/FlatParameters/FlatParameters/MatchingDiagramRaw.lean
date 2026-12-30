import FlatParameters.MatchingAction
import FlatParameters.MatchingArrows

/-! Specialize the corner transport at the two order proofs. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open ShortEdges (Frame setup applyFrame)

def diagram (b : Form) (d : Frame) (h a f : Form) := square (sectionsOf d a f)
  (taggedMap d a f) (pointedMap d a f) (restrict d h a f) (restrictTags b d h a f)
def diagramParams (k : Disjunction.Binder) (body : Form → Form → Form) :=
  k transportType fun b => k (liftOrderType b) (body b)
def corner (d : Frame) (h a f : Form) (k : Disjunction.Binder) (body :
    Form → Frame → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  diagramParams k fun b see =>
  k (sectionsOf d a f) fun z =>
    let o := Horn.ord d.m d.b d.b
    let t := lam o fun u => fst (app z (Horn.atPoint d.i d.m d.b d.b u))
    let x := app a d.b
    let y := app f d.b
    let m := lam o fun u =>
      app (snd (app z (Horn.atPoint d.i d.m d.b d.b u))) (refl d.b)
    let g := values d.i (RelativeGluing.slice d.i (diag d h) z)
    let v := lam (eq (app t (app h d.b)) y) (pair (pointed d a f) g)
    body b d h a f see t o x y m v

def diagramTerm (d : Frame) (h a f : Form) := corner d h a f lam fun _ d h a f see t o x y m v =>
  let k := six see o x t y m (app d.v d.b)
  let l := two k (app h d.b) (chosen d h)
  two l (pointed d a f) v
def rawDiagram (d : Frame) (h a f : Form) := corner d h a f all fun b d h _ _ _ t _ x y m v =>
  let i := app d.v d.b
  let j := app h d.b
  let g := t
  eq (app v (six b x (app g j) (app g i) y (ap g (chosen d h)) (app m i))) (app v (app m j))
open ShortEdges (actual)
open FixedEdge (A Y)
def actualTerm := diagramTerm actual (constant .leSelf) A Y 2
def actualType := rawDiagram actual (constant .leSelf) A Y 2
theorem rawDiagramChecked (Γ : Env) : Judges (env Γ) actualTerm actualType :=
  checkedHere (x:=diagramTerm model self fam sec 8) (t:=rawDiagram model self fam sec 8)
    Γ (by unfold valid; decide +kernel)

end RSTT.FlatParameters.Derivation.Matching
