import FlatParameters.TraceAtValues
import FlatParameters.TraceBridge

namespace RSTT.FlatParameters.Realization
open TT Form Derivation
set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

def contractZero := evaluate (evaluate (evaluate (shift 0 Segment.bottom.read)
  I (.basic .meet)) (.basic .lo) (.basic .orderUnique)) (.basic .meetComm) (.basic .botLe)
def traceOnLine (w : Expr) := evaluate (evaluate (evaluate (evaluate (evaluate
  w I (.basic .meet)) (.var 3) (.basic .lo)) (.basic .botLe) (.basic .leSelf))
  (.basic .orderUnique) contractZero) (.var 0) (CutComposition.cutAt 0)
def onFaces (v : Expr) :=
  Expr.two .app (evaluate (evaluate v (.basic .hi) (TT.simplex 0)) (TT.edge01 0)
    (TT.edge12 0)) (TT.diagonal 0)
def assembled := Expr.two .app (onFaces (traceOnLine (shift 0 Trace.bridge.read))) valComposition

def markedComposition := (Trace.dest 0 (LocalSelection.code Form.I)
  (Triangle.symbol .meet) (Script.free 0) (Triangle.symbol .lo)
  (Triangle.symbol .botLe) (Triangle.symbol .leSelf) (Triangle.symbol .orderUnique)
  (fun _ => embed contractZero) (Script.free 3) (LocalSelection.code CutComposition.cutAt)
  (Triangle.symbol .hi) (LocalSelection.code TT.simplex) (LocalSelection.code TT.edge01)
    (LocalSelection.code TT.edge12) (LocalSelection.code TT.diagonal) 4).raw

theorem cutActual (Γ : Env) : Judges Γ (CutComposition.cutAt 0)
    (I.fn (all Form.I CutComposition.K 0)) := by
  have s : Judges Γ (I.fn (all Form.I CutComposition.K 0)) (.univ 0) :=
    closed (TT.checked 70 rfl) Γ
  exact (Principal.cutTyped Γ).conv s (.bind (.refl _) (.bind (.refl _) .beta))

theorem assembledTyped (Γ : Env) : Judges (context Γ) assembled markedComposition := by
  let Δ := context Γ
  have f : Judges Δ (TT.edge01 0) (I.fn (TT.simplex 0)) := closed (TT.checked 70 rfl) Δ
  have j : Judges Δ (TT.edge12 0) (I.fn (TT.simplex 0)) := closed (TT.checked 70 rfl) Δ
  have d : Judges Δ (TT.diagonal 0) (I.fn (TT.simplex 0)) := closed (TT.checked 70 rfl) Δ
  have c := ((Segment.bottomTyped.closed 0 Δ).app (.basic .interval)).app (.basic .meet)
  have b := (((c.app (.basic .lo)).app (.basic .orderUnique)).app (.basic .meetComm)).app (.basic .botLe)
  have z : Judges Δ (all (app Principal.ki Form.lo)
      (eq (app Principal.startAt Form.lo)) 0) (.univ 0) := by
    have k : Judges Δ (app Principal.ki Form.lo 0) (.univ 0) := closed (TT.checked 77 rfl) Δ
    have t : Judges Δ (app Principal.startAt Form.lo 0) (CutComposition.K Form.lo 0) :=
      closed (TT.checked 77 rfl) Δ
    have y := t.conv k (.symm .beta)
    exact .pi k (.ident (k.wk _) (y.wk _) .here)
  have q := b.conv z (.symm (.bind .beta (.two .beta (.refl _))))
  have p := ((Trace.bridgeTyped.closed 0 Δ).app (.basic .interval)).app (.basic .meet)
  have h := (((p.app (lineAt Γ)).app (.basic .lo)).app (.basic .botLe)).app (.basic .leSelf)
  have w := (((h.app (.basic .orderUnique)).app q).app (inputAt Γ)).app (cutActual Δ)
  have r := (w.app (.basic .hi)).app (Triangle.shapeTyped Δ)
  exact (((r.app f).app j).app d).app (valCompositionTyped Γ)

end RSTT.FlatParameters.Realization
