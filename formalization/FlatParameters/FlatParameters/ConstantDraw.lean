import FlatParameters.ConstantGood

namespace RSTT.FlatParameters.Stationary
open TT Form Derivation Realization
set_option maxRecDepth 43000
set_option maxHeartbeats 15500000

def withShape (w : Expr) := evaluate (evaluate (evaluate w I (.basic .meet))
  (.var 3) (.basic .lo)) (.basic .botLe) (.basic .leSelf)
def withInput := evaluate (evaluate (evaluate (withShape (shift 0 Constant.focus.read))
  (.basic .orderUnique) (.basic .hi)) (.basic .leTop) (.basic .unit)) (TT.collapse 0) (.var 0)
def withCut := evaluate withInput contractZero (CutComposition.cutAt 0)
def drawn := Expr.two .app (evaluate withCut diagram specialize) agreeable

def start := (Constant.select iS mS (Script.free 0) bS lS dS kS (Script.free 3) 4).raw
def expanded := (Constant.select iS mS (Script.free 0) bS lS dS kS
  (Script.lam iS (Script.app (Script.free 3))) 4).raw
def stationary := all Form.I fun i => all Form.I fun j => eq (app s i) (app s j)
def expand := Expr.two .app (evaluate (withShape (shift 0 Constant.toExpanded.read))
  (.basic .orderUnique) (atZero 4)) (.var 0)

theorem expandTyped (Γ : Env) : Judges (stage Γ) expand (start.fn expanded) := by
  have p := ((Constant.toExpandedTyped.closed 0 (stage Γ)).app (.basic .interval)).app (.basic .meet)
  have h := (((p.app (ZTyped Γ)).app (.basic .lo)).app (.basic .botLe)).app (.basic .leSelf)
  exact ((h.app (.basic .orderUnique)).app (atZeroTyped Γ)).app (sTyped Γ)

theorem zeroTyped (Δ : Env) : Judges Δ contractZero (all (app Principal.ki Form.lo)
    (eq (app Principal.startAt Form.lo)) 0) := by
  have c := ((Segment.bottomTyped.closed 0 Δ).app (.basic .interval)).app (.basic .meet)
  have b := (((c.app (.basic .lo)).app (.basic .orderUnique)).app (.basic .meetComm)).app (.basic .botLe)
  have z : Judges Δ (all (app Principal.ki Form.lo)
      (eq (app Principal.startAt Form.lo)) 0) (.univ 0) := by
    have k : Judges Δ (app Principal.ki Form.lo 0) (.univ 0) := closed (TT.checked 77 rfl) Δ
    have t : Judges Δ (app Principal.startAt Form.lo 0) (CutComposition.K Form.lo 0) :=
      closed (TT.checked 77 rfl) Δ
    have y := t.conv k (.symm .beta)
    exact .pi k (.ident (k.wk _) (y.wk _) .here)
  exact b.conv z (.symm (.bind .beta (.two .beta (.refl _))))

theorem drawnTyped (Γ : Env) : Judges (stage Γ) drawn (expanded.fn (stationary 4)) := by
  let Δ := stage Γ
  have p := ((Constant.lineTyped.closed 0 Δ).app (.basic .interval)).app (.basic .meet)
  have h := (((p.app (ZTyped Γ)).app (.basic .lo)).app (.basic .botLe)).app (.basic .leSelf)
  have j := ((h.app (.basic .orderUnique)).app (.basic .hi)).app (.basic .leTop)
  have c : Judges Δ (TT.collapse 0) (I.fn (.basic .unit)) := closed (TT.checked 40 rfl) Δ
  have f := ((j.app (.basic .unit)).app c).app (sTyped Γ)
  have g := ((f.app (zeroTyped Δ)).app (cutActual Δ)).app (diagramTyped Γ)
  exact (g.app (specializeTyped Γ)).app (agreeableTyped Γ)

end RSTT.FlatParameters.Stationary
