import FlatParameters.PromotionCorrections

/-! Compare with the entire chosen section over the identity line. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Corners.Trace
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5200000

def problem (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
       Form → Form → Form → Form → Form → Form) :=
  Horn.frame bind fun a b e o s => bind (op a) fun m =>
  bind (beginAt a b m) fun p => bind (endAt a e m) fun q =>
  bind (result a b e o m p q) fun z =>
  bind (arr a (U 0)) fun u => bind (Diagonal.required a b e o u) fun h =>
  bind (lifts a b u) fun v => bind (initialValue a b u v) fun y =>
  bind (constantValue a b u v) fun c => bind (app u b) (k a b e o s m p q z u h v y c)

def viaEndpoints (a b e m p q u v x : Form) :=
  lam a (endpoint e m p q (marked a b u v x))
def viaSelection (a b u v x : Form) :=
  lam a (sectionAt a b (marked a b u v x))

def compareTerm := lam originType fun init => lam stationaryType fun base =>
  problem lam fun a b _ _ s _ _ _ z u h v y c x =>
    let applyAt := fun f => two (six f a b s u v y) c x
    six z u h x (marked a b u v x) (applyAt init) (applyAt base)

def compareType := problem all fun a b e _ _ m p q _ u _ v _ _ x =>
  eq (viaEndpoints a b e m p q u v x) (viaSelection a b u v x)
def comparisonType := problem all fun a b e _ _ m p q _ u _ v _ _ x =>
  eq (viaEndpoints a b e m p q u v x) (lam a (app (two v (ident a) x)))
def compareArgs := arr originType (arr stationaryType compareType)

theorem compareChecked : Every .empty (compareTerm 0) (compareArgs 0) :=
  validate (by unfold accepts; decide +kernel)

theorem comparisonTyped : Every .empty (comparisonType 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem selectionBeta : Conv (compareType 0) (comparisonType 0) := by
  iterate 15 apply Conv.bind (.refl _)
  apply Conv.two (.refl _)
  apply Conv.bind (.refl _)
  exact ((conversion _ _ 56).get (by decide +kernel)).down

def compareOp := two compareTerm originOp stationary
theorem compareReady : Every .empty (compareOp 0) (comparisonType 0) :=
  ((compareChecked.app originReady).app stationaryChecked).conv comparisonTyped selectionBeta

end RSTT.FlatParameters.Derivation.Promotion.Corners.Trace
