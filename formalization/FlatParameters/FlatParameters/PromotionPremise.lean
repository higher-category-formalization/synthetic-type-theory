import FlatParameters.PromotionRawRebuild

/-! Formation of the exact reconstruction premise in the square context. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Square
open Corners.Trace
open Corners.Trace.Rows (D H A)
open Transpose (add)
def recScope :=
  let s := Extension.testScope.bind (reflexive (free 0) (free 3) 11)
  s.bind (unique (free 0) (free 3) 12)
def recAt := Extension.reconstruct (free 0) (free 1) (free 3) (free 5)
  (free 11) (free 12) (free 8) Extension.moveOn (free 10)
def recParams := add (add (add Rows.args (Extension.Q D 2)) (same 0)) (uniq 0)

theorem recChecked : Every recScope.env (recAt 13) (.univ 0) := by
  have h := ((check (colimits 115) recScope (embed (recAt 13)) (.univ 0)).get
    (by decide +kernel)).down
  rw [raw_embed] at h
  exact h

theorem recMap (Γ : Env) : SubOK recScope.env (Input.stage Γ) recParams :=
  @Transpose.extend _ _ _ _ .plain _
    (@Transpose.extend _ _ _ _ .plain _ (Extension.inputMap Γ) (.basic .leSelf))
    (.basic .orderUnique)

theorem inputTyped (Γ : Env) : Judges (Input.stage Γ) (Extension.input 2) (.univ 0) := by
  have h : Rises 0 recScope.env recScope.env := by
    iterate 13 apply Rises.snoc
    exact Rises.empty 0 _
  exact (recChecked h).replace (recMap Γ)

def injective := all (TT.dtriangle A) fun x => all (TT.dtriangle A) fun y =>
  arr (TT.localEdge A (TT.side x)) (arr (TT.localEdge A (TT.side y))
    (arr (eq (TT.diag x) (TT.diag y)) (eq x y)))
def test := detection I lo hi meet D
def goal := arr injective (arr Extension.admit (arr test Extension.input))
theorem injectiveTyped (Γ : Env) : Judges (Input.stage Γ) (injective 2) (.univ 0) := by
  have h : Judges ((Input.stage Γ).bind (Bottom.family 0)) (Bottom.solveType 1) (.univ 0) :=
    ofOld (g:=[Bottom.family 0]) (TT.checked 140 (by decide +kernel)) (Extends.empty.bind _)
  exact h.inst (Rows.rowTyped Γ)
theorem testTyped (Γ : Env) : Judges (Input.stage Γ) (test 2) (.univ 0) :=
  ofOld (TT.checked 115 (by decide +kernel)) (Rows.ext Γ)

theorem goalTyped (Γ : Env) : Judges (Input.stage Γ) (goal 2) (.univ 0) := by
  have s := Judges.pi (testTyped Γ) ((inputTyped Γ).wk (test 2))
  have q := Judges.pi (Extension.admitTyped Γ) (s.wk (Extension.admit 2))
  exact .pi (injectiveTyped Γ) (q.wk (injective 2))

end Square
end RSTT.FlatParameters.Derivation.Promotion.Interpolation
