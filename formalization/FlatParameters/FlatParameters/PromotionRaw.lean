import FlatParameters.PromotionRow

/-! The comparison at a concrete small square, with the literal inner horn condition. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Corners.Trace
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5200000

namespace Rows

def valueAt (d w : Form) := viaEndpoints I lo hi lines beginProof endProof
  (bottom I lo d) (take d w)
def chosen (w x : Form) := fst (three w lo (ident I) x)
def target (w x : Form) := lam I (app (chosen w x))
def lhs (d w x : Form) := app (Geometry.canonical I lo d low (normalized d (select d w))) x

def raw := all X fun x => eq (valueAt D H x) (lam I (app (two S (ident I) x)))
def actualL := all X fun x => eq (lhs D H x) (target H x)

def context (Γ : Env) := ((Input.stage Γ).bind (J 2)).bind (C 3)
def atData (Γ : Env) :=
  let q := Input.stage Γ
  ((q.bind (J 2)).bind (C 3)).bind (X 4)

def compare :=
  let u := evaluate actual (A 4) (.var 1)
  Expr.two .app (evaluate u (S 4) (K 4)) (.var 0)

theorem rawTyped (Γ : Env) : Judges (context Γ) compare (raw 4) := by
  let Δ := Input.stage Γ
  let j := J 2
  let c := C 3
  have h : Judges (context Γ) (.var 1) (J 4) := (Judges.here (Γ:=Δ) (a:=j)).wk c
  have hj := h.conv (((testTyped Γ).wk j).wk c) ((innerBeta.ren Nat.succ).ren Nat.succ)
  have a := ((rowTyped Γ).wk j).wk c
  have b := ((sectionsTyped Γ).wk j).wk c
  have y := ((startTyped Γ).wk j).wk c
  have w : Judges (context Γ) (.var 0) (C 4) := Judges.here
  exact (((((actualTyped (context Γ)).app a).app hj).app b).app y).app w

theorem rawBeta : Conv (raw 4) (actualL 4) := by
  apply Conv.bind (.refl _)
  exact ((conversion _ _ 100).get (by decide +kernel)).down

end Rows
end RSTT.FlatParameters.Derivation.Promotion.Corners.Trace
