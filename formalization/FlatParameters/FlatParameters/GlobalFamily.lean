import FlatParameters.GlobalBridge
import FlatParameters.PromotionTheorem

namespace RSTT.FlatParameters.Derivation.Promotion.DiagramTest
open TT TT.Form TT.Induction Disjunction Horn Geometry Extension
set_option maxRecDepth 32000
set_option maxHeartbeats 9400000

open Squares
def binders := (generic.bind (U 1 4)).bind (arr (free 4) (U 0) 5)
def localChoices := overLocal ii oo (free 4) (free 5) pp 6
def globalChoices := overGlobal ii oo (free 4) (free 5) tt 6
def promotes (i o p t x h : Form) := arr (overLocal i o x h p)
  (all (arr i (arr i x)) fun z => along i o p t (perSquare i h z))
def promotionType := promotes ii oo pp tt (free 4) (free 5) 6
theorem shiftZero (a : Expr) : shift 0 a = a := by
  induction a with
  | two o x y ih jh => cases o <;> simp [shift,opAt,ih,jh]
  | _ => simp_all [shift]
theorem recognize {a : Expr}
    (h : (check (colimits 100) binders (embed a) (.univ 1)).isSome) :
    Judges binders.env a (.univ 1) := by
  have e := ((check (colimits 100) binders (embed a) (.univ 1)).get h).down
  rw [raw_embed] at e
  have r : Rises 0 binders.env binders.env := by
    iterate 6 apply Rises.snoc
    exact Rises.empty 0 _
  have v := e r
  rw [shiftZero] at v
  exact v
theorem lOpen : Judges binders.env localChoices (.univ 1) := recognize (by decide +kernel)
theorem gOpen : Judges binders.env globalChoices (.univ 1) := recognize (by decide +kernel)
theorem pOpen : Judges binders.env promotionType (.univ 1) := recognize (by decide +kernel)

open Transpose (add)
def assigned := add (add actual (X 2)) (A 2)
def L := overLocal I lo X A P
def G := overGlobal I lo X A T
def step := promotes I lo P T X A
theorem actualOK (Γ : Env) : SubOK binders.env (base Γ 1) assigned := by
  unfold binders assigned
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (familyTyped Γ 1)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (Squares.pointTyped Γ 1)
  exact replaceData _
theorem lTyped (Γ : Env) : Judges (base Γ 1) (L 2) (.univ 1) :=
  lOpen.replace (actualOK Γ)
theorem gTyped (Γ : Env) : Judges (base Γ 1) (G 2) (.univ 1) :=
  gOpen.replace (actualOK Γ)
theorem stepTyped (Γ : Env) : Judges (base Γ 1) (step 2) (.univ 1) :=
  pOpen.replace (actualOK Γ)

end RSTT.FlatParameters.Derivation.Promotion.DiagramTest
