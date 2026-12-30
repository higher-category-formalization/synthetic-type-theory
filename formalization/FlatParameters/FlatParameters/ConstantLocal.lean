import FlatParameters.ConstantTransition

namespace RSTT.FlatParameters.Stationary
open TT Form Derivation Realization
set_option maxRecDepth 43000
set_option maxHeartbeats 15500000

def compose (a f g : Expr) := Expr.bind .lam a
  (.two .app (g.wk 0) (.two .app (f.wk 0) (.var 0)))
theorem composeTyped {Γ : Env} {a b c f g : Expr} (u : Judges Γ a (.univ 0))
    (v : Judges Γ f (a.fn b)) (w : Judges Γ g (b.fn c)) :
    Judges Γ (compose a f g) (a.fn c) :=
  .lam u ((w.wkFn a).applyFn ((v.wkFn a).applyFn .here))

def rawSection := compose target expand drawn

theorem rawSectionTyped (Γ : Env) : Judges (stage Γ) rawSection (target.fn (stationary 4)) := by
  have t := targetTyped Γ
  have l := longTyped Γ
  have f : Judges (stage Γ) (stationary 4) (.univ 0) :=
    ofOld (g:=[sect,rz,sg,Realization.U]) (TT.checked 95 (by decide +kernel))
      (Extends.bind (Extends.bind (Extends.bind (Extends.empty.bind _) _) _) _)
  have a := (expandTyped Γ).conv (t.fn l) (.bind targetBeta (convWk longBeta))
  have b := (drawnTyped Γ).conv (l.fn f) (.bind longBeta (.refl _))
  exact composeTyped t a b

def result := Expr.bind .lam Realization.U
  (.bind .lam sg (.bind .lam rz (.bind .lam sect rawSection)))
def constancy := all (Form.U 0) fun X => arr (TT.segal X) (arr (TT.rezk X)
  (all (arr Form.I X) fun t => arr (TT.localEdge (lam Form.I fun _ => X) t)
    (all Form.I fun i => all Form.I fun j => eq (app t i) (app t j))))

theorem constantTyped (Γ : Env) : Judges Γ result (constancy 0) := by
  have r := rawSectionTyped Γ
  exact .lam (.typeU 0) (.lam (sgTyped Γ) (.lam (rzTyped Γ) (.lam (sectTyped Γ) r)))

end RSTT.FlatParameters.Stationary
