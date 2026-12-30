import FlatParameters.LoopAtEnds
import FlatParameters.ConstantCombine

namespace RSTT.FlatParameters.Stationary
open Realization
open TT Form Derivation
set_option maxRecDepth 38000
set_option maxHeartbeats 15500000

def assembledOnLine := evaluate (Expr.two .app (traceOnLine (shift 0 Constant.combined.read))
  (.basic .hi)) Principal.lowerCut Principal.upperCut
def applyFaces := Expr.two .app (evaluate (evaluate assembledOnLine (TT.simplex 0) (TT.edge01 0))
  (TT.edge12 0) (TT.diagonal 0)) cb
def returnFace := evaluate applyFaces ce assembled

open Triangle (symbol)
def iS := symbol .interval
def mS := symbol .meet
def bS := symbol .lo
def eS := symbol .hi
def lS := symbol .botLe
def hS := symbol .leTop
def dS := symbol .leSelf
def kS := symbol .orderUnique
def trace (u x : Script) :=
  Segment.follow 0 iS mS u bS lS dS kS (fun _ => embed contractZero)
    x (LocalSelection.code CutComposition.cutAt)
def universal (u x : Script) := Constant.request 0 iS (LocalSelection.code TT.simplex)
  (LocalSelection.code TT.edge12) (LocalSelection.code TT.diagonal)
  (Segment.sections iS u) (Script.app u bS) (Segment.point iS u bS)
  (Segment.simplex iS mS u) (Segment.restriction iS mS u bS lS dS kS) x (trace u x)
def request := (universal (Script.free 0) (Script.free 3) 4).raw

theorem returnFaceTyped (Γ : Env) : Judges (context Γ) returnFace request := by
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
  have p := ((Constant.combinedTyped.closed 0 Δ).app (.basic .interval)).app (.basic .meet)
  have h := (((p.app (lineAt Γ)).app (.basic .lo)).app (.basic .botLe)).app (.basic .leSelf)
  have w := (((h.app (.basic .orderUnique)).app q).app (inputAt Γ)).app (cutActual Δ)
  have s := ((w.app (.basic .hi)).app (Principal.lowerTyped Δ)).app (Principal.upperTyped Δ)
  have r := (((s.app (Triangle.shapeTyped Δ)).app f).app j).app d
  exact ((r.app (cbTyped Δ)).app (ceTyped Δ)).app (assembledTyped Γ)

end RSTT.FlatParameters.Stationary
