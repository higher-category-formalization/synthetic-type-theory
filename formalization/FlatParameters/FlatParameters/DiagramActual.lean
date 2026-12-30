import FlatParameters.CutInstance

namespace RSTT.FlatParameters.Derivation.Principal
open TT TT.Form TT.Induction Disjunction Horn Relative.Lattice CutComposition
set_option maxRecDepth 22000
set_option maxHeartbeats 5300000

def iv := Form.I 0
def part := ((Expr.two .app (evaluate (shift 0 Compose.compose.read) iv (.basic .lo)) (.basic .hi)))
def onShape := evaluate (evaluate part (TT.simplex 0) (TT.edge01 0)) (TT.edge12 0) (TT.diagonal 0)
def scheme := Expr.two .app (evaluate onShape (ki 0) (cutAt 0)) (index 0)

def front (x : Expr) :=
  Expr.two .app (evaluate (evaluate x iv (.basic .meet)) (.basic .meetAssoc) (.basic .leSelf))
    (.basic .orderUnique)
def lowerCut := evaluate (front (shift 0 Segment.atStart.read)) (.basic .lo) (.basic .botLe)
def upperCut := Expr.two .app (evaluate (front (shift 0 Segment.atFinish.read))
  (.basic .hi) (.basic .leTop)) (.basic .meetComm)

theorem lowerTyped (Γ : Env) :
    Judges Γ lowerCut (eq (app cutAt Form.lo) startAt 0) := by
  have l := (Segment.atStartTyped.closed 0 Γ).app (.basic .interval)
  have v := (((l.app (.basic .meet)).app (.basic .meetAssoc)).app (.basic .leSelf)).app (.basic .orderUnique)
  exact (v.app (.basic .lo)).app (.basic .botLe)

theorem upperTyped (Γ : Env) :
    Judges Γ upperCut (eq (app cutAt Form.hi) stopAt 0) := by
  have l := (Segment.atFinishTyped.closed 0 Γ).app (.basic .interval)
  have v := (((l.app (.basic .meet)).app (.basic .meetAssoc)).app (.basic .leSelf)).app (.basic .orderUnique)
  exact ((v.app (.basic .hi)).app (.basic .leTop)).app (.basic .meetComm)

def traceMap (p : Form) := lam (mapsOn Form.I meet p) fun x =>
  lam Form.I fun j => lam Form.I fun i => two x i (two cutAt j i)
def along (e h x : Form) := all Form.I fun j => eq (app h (app e j)) (app x j)
def joined (z v r : Form) := all v fun x => all v fun y =>
  arr (eq (two r x Form.hi) (two r y Form.lo))
    (sum (arr TT.simplex z) fun h =>
      Form.prod (along TT.edge01 h (app r x)) (Form.prod (along TT.edge12 h (app r y))
        (sum v fun s => along TT.diagonal h (app r s))))
def joinedAt (p : Form) :=
  joined (all Form.I (app p)) (mapsOn Form.I meet p) (traceMap p)
def schemeType :=
  all (arr Form.I (U 0)) fun p => all slices fun l => all slices fun h =>
    arr (eq (app cutAt Form.lo) l) (arr (eq (app cutAt Form.hi) h)
      (arr (all (mapsOn Form.I meet p) fun x => all (mapsOn Form.I meet p) fun y =>
        arr (all Form.I fun i => eq (two x i (app h i)) (two y i (app l i)))
          (all Form.I fun i => sum (arr TT.simplex (app p i))
            (withEdges Form.I Form.lo Form.hi meet (constant .botLe) (constant .leTop)
              (constant .leSelf) cutAt x y i))) (joinedAt p)))

theorem schemeTyped (Γ : Env) : Judges Γ scheme (schemeType 0) := by
  have k : Judges Γ (ki 0) (arr Form.I (U 0) 0) := closed (TT.checked 60 rfl) Γ
  have v' : Judges Γ (index 0) (all Form.I (fun i => arr (K i) Form.I) 0) :=
    closed (TT.checked 75 rfl) Γ
  have w' : Judges Γ (all Form.I (fun i => arr (app ki i) Form.I) 0) (.univ 0) :=
    closed (TT.checked 75 rfl) Γ
  have v : Judges Γ (index 0) (all Form.I (fun i => arr (app ki i) Form.I) 0) :=
    v'.conv w' (.bind (.refl _) (.bind (.symm .beta) (.refl _)))
  have f : Judges Γ (TT.edge01 0) (iv.fn (TT.simplex 0)) := closed (TT.checked 75 rfl) Γ
  have g : Judges Γ (TT.edge12 0) (iv.fn (TT.simplex 0)) := closed (TT.checked 75 rfl) Γ
  have d : Judges Γ (TT.diagonal 0) (iv.fn (TT.simplex 0)) := closed (TT.checked 75 rfl) Γ
  have w := ((Compose.composeTyped.closed 0 Γ).app (.basic .interval)).app (.basic .lo)
  have u := (w.app (.basic .hi)).app (Triangle.shapeTyped Γ)
  exact (((((u.app f).app g).app d).app k).app (cutTyped Γ)).app v

end RSTT.FlatParameters.Derivation.Principal
