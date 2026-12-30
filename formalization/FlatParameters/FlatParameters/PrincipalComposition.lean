import FlatParameters.DiagramActual

namespace RSTT.FlatParameters.Derivation.Principal
open TT TT.Form TT.Induction Disjunction Horn Relative.Lattice CutComposition
set_option maxRecDepth 22000
set_option maxHeartbeats 5300000

def fam := arr Form.I (U 0) 0
def hypothesis := CutComposition.segal (free 0) 1
def composition := Expr.bind .lam fam (.bind .lam hypothesis
  (.two .app (evaluate (Expr.two .app (evaluate scheme (.var 1) (startAt 0)) (stopAt 0))
      lowerCut upperCut)
    (evaluate operation (.var 1) (.var 0))))
def specification := all (arr Form.I (U 0)) fun p => arr (CutComposition.segal p) (joinedAt p)

theorem compositionTyped (Γ : Env) : Judges Γ composition (specification 0) := by
  let Δ := (Γ.bind fam).bind hypothesis
  have t : Judges Γ fam (.univ 1) := closed (TT.checked 50 rfl) Γ
  have h : Judges (Γ.bind fam) hypothesis (.univ 0) :=
    ofOld (g:=[fam]) (TT.checked 100 rfl) (Extends.empty.bind _)
  have p : Judges Δ (.var 1) fam := Judges.here.wk _
  have s : Judges Δ (.var 0) (hypothesis.wk 0) := .here
  have c : Judges Δ (slices 0) (.univ 0) := closed (TT.checked 70 rfl) Δ
  have x : Judges Δ (startAt 0) (all Form.I K 0) := closed (TT.checked 70 rfl) Δ
  have y : Judges Δ (stopAt 0) (all Form.I K 0) := closed (TT.checked 70 rfl) Δ
  have q : Conv (all Form.I K 0) (slices 0) := .bind (.refl _) (.symm .beta)
  have v := (((schemeTyped Δ).app p).app (x.conv c q)).app (y.conv c q)
  have u := (v.app (lowerTyped Δ)).app (upperTyped Δ)
  exact .lam t (.lam h (u.app (((diagramTyped Δ).app p).app s)))

end RSTT.FlatParameters.Derivation.Principal
