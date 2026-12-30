import FlatParameters.VertexJoining

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def link := lam startSpec fun x => lam endSpec fun y => lam joinSpec fun z =>
  halves lam fun a b e m s t u l r f p q =>
    let first := six (six x a b e m s t) u l r f p q
    let last := six (six y a b e m s t) u l r f p q
    three (six z a b e u f p) q first last
def linkSpec := halves all fun a b e _ _ _ u _ _ f p q => linkResult a b e u f p q
def linkType := arr startSpec (arr endSpec (arr joinSpec linkSpec))
theorem linkChecked : Every .empty (link 0) (linkType 0) :=
  validate (by unfold accepts; decide +kernel)

def congruent :=
  lam (U 0) fun a => lam (arr a (U 0)) fun d =>
  lam (all a (app d)) fun w =>
  lam a fun i => lam a fun j => lam (eq i j) fun p =>
  lam (app d i) fun x => lam (app d j) fun y =>
  lam (eq x (app w i)) fun u => lam (eq y (app w j)) fun v =>
    let h := carry 0 a d i x j p
    let t := lam (app d i) fun z => eq (carry 0 a d i z j p) (app w j)
    let q := carry 0 (app d i) t (app w i) (Induction.action 0 a d w i j p)
      x (back 0 (app d i) x (app w i) u)
    chain 0 (app d j) h (app w j) y q (back 0 (app d j) y (app w j) v)
def congruentType :=
  all (U 0) fun a => all (arr a (U 0)) fun d =>
  all (all a (app d)) fun w =>
  all a fun i => all a fun j => all (eq i j) fun p =>
  all (app d i) fun x => all (app d j) fun y =>
  arr (eq x (app w i)) (arr (eq y (app w j)) (Induction.over 0 a d i x j y p))
theorem congruentChecked : Every .empty (congruent 0) (congruentType 0) :=
  validate (by unfold accepts; decide +kernel)

def linkOp := Expr.two .app (evaluate (link 0) firstHalf lastHalf) joined
theorem linkTyped (Γ : Env) : Judges Γ linkOp (linkSpec 0) := by
  have v : Judges Γ (link 0) (linkType 0) := linkChecked.closed 0 Γ
  exact ((v.app (firstTyped Γ)).app (lastTyped Γ)).app (joinedReady.closed 0 Γ)

end RSTT.FlatParameters.Derivation.Promotion.Vertices
