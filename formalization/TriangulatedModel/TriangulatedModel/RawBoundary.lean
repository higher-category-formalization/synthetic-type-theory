import FlatParameters.Closed
import TriangulatedSyntax.Local

/-! # The boundary projections and common path in the original syntax -/
namespace RSTT.Triangulated.Context.A2.RawBoundary
open TT FlatParameters
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def A := Form.free 0
def t := Form.free 1
def edge := (Expr.univ 0).power
def context (Γ : Env) := (Γ.bind edge).bind (TT.dtriangle A 1)
def restrict := Form.app (TT.toBoundary A) t 2

theorem typed (Γ : Env) :
    Judges (context Γ) restrict (TT.boundary A 2) :=
  ofOld (g := [TT.dtriangle A 1,edge]) (TT.checked 100 rfl)
    (Extends.bind (Extends.empty.bind _) _)

theorem projections :
    Conv (.one .fst restrict) (TT.side t 2) ∧
    Conv (.one .fst (.one .snd restrict)) (TT.diag t 2) ∧
    Conv (.one .snd (.one .snd restrict)) (TT.common t 2) := by
  have h : Conv restrict (TT.sides A (TT.side t) (TT.diag t) (TT.common t) 2) := .beta
  exact ⟨.trans (.one h) .fst,.trans (.one (.trans (.one h) .snd)) .fst,
    .trans (.one (.trans (.one h) .snd)) .snd⟩

theorem faces (Γ : Env) :
    Judges Γ (TT.edge01 0) (Form.arr Form.I TT.simplex 0) ∧
    Judges Γ (TT.edge12 0) (Form.arr Form.I TT.simplex 0) ∧
    Judges Γ (TT.diagonal 0) (Form.arr Form.I TT.simplex 0) :=
  ⟨closed (TT.checked 64 rfl) Γ,closed (TT.checked 64 rfl) Γ,closed (TT.checked 64 rfl) Γ⟩

end RSTT.Triangulated.Context.A2.RawBoundary
