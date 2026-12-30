import FlatParameters.PromotionProp

/-! The local predicate and the chosen edge with its starting path are both propositions. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Extension
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

open Corners.Trace
open Corners.Trace.Rows (D H A)

def complete (Γ : Env) := ((Input.stage Γ).bind (rez 2)).bind (seg 3)
def compareProof (k : Expr) := evaluate (.two .app k (A 4)) (.var 1) (.var 0)
def markedProof (k : Expr) := Expr.two .app (.two .app (LocalSelection.raw Selection.sufficient) (A 4))
    (compareProof k)

theorem rezTyped (Γ : Env) : Judges (Input.stage Γ) (rez 2) (.univ 0) :=
  (Pointed.evidenceTyped (Input.stage Γ)).inst (Rows.rowTyped Γ)
theorem segTyped (Γ : Env) : Judges (Input.stage Γ) (seg 2) (.univ 0) :=
  by
    have h : Judges ((Input.stage Γ).bind LocalSelection.edge)
        (Realization.segal (free 0) 1) (.univ 0) :=
      ofOld (g:=[LocalSelection.edge]) (TT.checked 115 rfl) (Extends.empty.bind _)
    exact h.inst (Rows.rowTyped Γ)
theorem onlyBeta : Conv (LocalSelection.each A 4) (fixed 4) :=
  .bind .beta (.bind (.bind (.refl _) (.bind (.two (.symm .beta) (.refl _)) (.symm .beta)))
    (.bind (.bind (.refl _) (.bind (.two (.symm .beta) (.refl _)) (.symm .beta))) (.refl _)))

theorem applying (Γ : Env) {k : Expr}
    (m : Judges (complete Γ) k (Realization.conditional LocalSelection.compared)) :
    Judges (complete Γ) (markedProof k) (fixed 4) := by
  let Δ := Input.stage Γ
  have v := ((Rows.rowTyped Γ).wk (rez 2)).wk (seg 3)
  have r : Judges (complete Γ) (.var 1) (rez 4) := (Judges.here (Γ:=Δ) (a:=rez 2)).wk (seg 3)
  have s : Judges (complete Γ) (.var 0) (seg 4) := Judges.here
  have u : Judges (complete Γ) (compareProof k) (LocalSelection.compared A 4) :=
    ((m.app v).app r).app s
  have c : Judges (complete Γ) (markedProof k) (LocalSelection.each A 4) :=
    ((LocalSelection.reattach (complete Γ)).app v).app u
  exact c.conv (((fixedTyped Γ).wk (rez 2)).wk (seg 3)) onlyBeta

def marked := markedProof (Realization.lambda (Realization.compare Realization.inverseData))

theorem markedTyped (Γ : Env) : Judges (complete Γ) marked (fixed 4) :=
  applying Γ (Realization.obligation (Realization.inverseDataTyped (complete Γ)))

def rest (d w : Form) :=
  let t := M d w
  arr (markedAt I lo low d t) (arr (belongs I lo low d t (Q d))
   (arr (two bearing d t) (arr (reconstruct I lo meet low same uniq d t (Q d))
     (universal I lo meet low same uniq d (Q d)))))

def chosen := evaluate (onTriangles solveOp) (D 2) (M D H 2)
def reduce := evaluate chosen (Q D 2) propProof
def remaining := Expr.two .app ((reduce.wk 0).wk 0) marked

theorem reduceTyped (Γ : Env) : Judges (Input.stage Γ) reduce (arr fixed (rest D H) 2) := by
  have d : Judges (Input.stage Γ) (D 2) Input.d := (Judges.here (Γ:=Γ) (a:=Input.d)).wk Input.h
  have p := ((intervalTyped (Input.stage Γ)).app d).app (moveTyped Γ)
  exact (p.app (qTyped Γ)).app (propTyped Γ)

theorem remainingTyped (Γ : Env) : Judges (complete Γ) remaining (rest D H 4) :=
  (((reduceTyped Γ).wk (rez 2)).wk (seg 3)).app (markedTyped Γ)

end RSTT.FlatParameters.Derivation.Promotion.Extension
