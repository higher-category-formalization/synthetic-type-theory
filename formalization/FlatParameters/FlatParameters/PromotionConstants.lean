import FlatParameters.ConstantUnit
import FlatParameters.PromotionLocalSide

namespace RSTT.FlatParameters.Derivation.Promotion.Computation
open TT TT.Form TT.Induction Disjunction Horn Geometry Corners.Trace
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def D := free 0
def H := free 1
def atDiag (d i : Form) := two d i i
def segals (d : Form) := all I fun i => TT.segal (atDiag d i)
def rezks (d : Form) := all I fun i => TT.rezk (atDiag d i)
def segments := segals D 2
def complete := rezks D 3
def data (Γ : Env) := ((Input.stage Γ).bind segments).bind complete
def index := free 4
def fiberAt := atDiag D index
def constantAt := constLine I fiberAt
def chosen := two H index (constLine I index)
def along := horizontal D index (constLine I index)
def localAt := TT.hasLocal constantAt 5
def alongAt := TT.hasLocal along 5

theorem typeAt (Γ : Env) : Judges ((Input.stage Γ).bind (I 0)) (atDiag D (free 2) 3) (.univ 0) :=
  ofOld (TT.checked 40 rfl) (Extends.bind (Rows.ext Γ) _)
theorem segmentsTyped (Γ : Env) : Judges (Input.stage Γ) segments (.univ 0) :=
  .pi (.basic .interval) (Triangle.segalTyped (typeAt Γ))

theorem completeTyped (Γ : Env) : Judges ((Input.stage Γ).bind segments) complete (.univ 0) := by
  have h : Judges ((Input.stage Γ).bind (I 0)) (TT.rezk (atDiag D (free 2)) 3) (.univ 0) :=
    (Stationary.completeTyped ((Input.stage Γ).bind (I 0))).inst (typeAt Γ)
  exact (Judges.pi (.basic .interval) h).wk segments

theorem fiberTyped (Γ : Env) : Judges ((data Γ).bind (I 0)) (fiberAt 5) (.univ 0) := by
  have v := ((((Judges.here (Γ:=Γ) (a:=Input.d)).wk Input.h).wk segments).wk complete).wk (I 0)
  exact (v.app .here).app .here

theorem conversionAt : Conv alongAt localAt := by
  have c : Conv (along 5) (constantAt 5) :=
    .bind (.refl _) (.two (.two (.refl _) .beta) (.refl _))
  exact convSub (s:=replaceAt 0 (along 5)) (t:=replaceAt 0 (constantAt 5))
    (by intro i; cases i with
        | zero => exact c
        | succ i => exact .refl _) (TT.hasLocal (free 0) 1)

theorem chosenTyped (Γ : Env) : Judges ((data Γ).bind (I 0)) (chosen 5) localAt := by
  let Δ := (data Γ).bind (I 0)
  have v := (((Judges.here (Γ:=Γ.bind Input.d) (a:=Input.h)).wk segments).wk complete).wk (I 0)
  have h : Judges Δ (chosen 5) alongAt :=
    (v.app .here).app (.lam (.basic .interval) (Judges.here.wk (I 0)))
  have l : Judges (Δ.bind LocalSelection.edge) (TT.hasLocal (free 0) 1) (.univ 0) :=
    ofOld (g:=[LocalSelection.edge]) (TT.checked 95 (by decide +kernel)) (Extends.empty.bind _)
  exact h.conv (l.inst (.lam (.basic .interval) ((fiberTyped Γ).wk _))) conversionAt

end RSTT.FlatParameters.Derivation.Promotion.Computation
