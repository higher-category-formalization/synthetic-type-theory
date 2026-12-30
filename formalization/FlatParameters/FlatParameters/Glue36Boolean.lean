import FlatParameters.Glue36Map

/-! Construct the Boolean endpoint map and dependent sections over it from the coproduct rule. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace A4
def bool (u : Form) := plus u u
def branches (p i b e u : Form) :=
  pair (Other.sumData 0 p u u (const (bool u) i)) (const u b) (const u e)
def full (s p i b e u : Form) :=
  five s p u u (const (bool u) i) (branches p i b e u)
def map (s p i b e u : Form) := fst (full s p i b e u)
def left (p u : Form) := fst (two p u u)
def right (p u : Form) := fst (snd (two p u u))
def over (i b e u m : Form) :=
  all (arr i (U 0)) fun d => arr (app d b) (arr (app d e) (all (bool u) fun x => app d (app m x)))
def params (k : Disjunction.Binder) (f : Form → Form → Form → Form → Form → Form → Form) :=
  k (Other.sumType 0) fun s => k (coproduct 0) fun p =>
  k (U 0) fun i => k i fun b => k i fun e => k (U 0) (f s p i b e)
def mapping := params lam map
def mappingType := params all fun _ _ i _ _ u => arr (bool u) i
def onLeft (_i b u m l : Form) := all u fun x => eq (app m (app l x)) b
def sideType := params all fun s p i b e u =>
  let m := map s p i b e u
  Form.prod (onLeft i b u m (left p u)) (onLeft i e u m (right p u))
def sideBody := params lam fun s p i b e u =>
  let m := map s p i b e u
  let z := Other.sumData 0 p u u (const (bool u) i)
  let l := onLeft i b u m (left p u)
  let r := onLeft i e u m (right p u)
  let x := snd (full s p i b e u)
  pair (Form.prod l r)
    (lam u fun v => ap (lam z fun t => app (fst t) v) x)
    (lam u fun v => ap (lam z fun t => app (snd t) v) x)
theorem mappingChecked : Every .empty (mapping 0) (mappingType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem sideChecked : Every .empty (sideBody 0) (sideType 0) :=
  validate (by unfold accepts; decide +kernel)
end A4

end RSTT.FlatParameters.Derivation.Glue36
