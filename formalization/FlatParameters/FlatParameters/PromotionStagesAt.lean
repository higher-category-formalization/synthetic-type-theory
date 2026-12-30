import FlatParameters.PromotionFixedEnds

/-! The interval instance. The remaining middle vertex is expressed as an ordinary row computation. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def high := constant .leTop
def idAt := two (five unitTerm I lo hi meet join) Corners.bot Corners.top
theorem identityAt (Γ : Env) : Judges Γ (idAt 0) (middleValue I lo hi meet join 0) := by
  have h : Judges Γ (unitTerm 0) (unitType 0) := unitChecked.closed 0 Γ
  have t := ((((h.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .join)
  exact (t.app (Corners.botTyped Γ)).app (Corners.topTyped Γ)

def selected (d u : Form) := conclusion I lo hi meet join same d u
def selectedType := all (domain I) fun d => all (through I meet d) (selected d)
def compiled :=
  let a := evaluate (evaluate (Corners.cut concludeOp) (same 0) (uniq 0)) (lowerOp 0) (upperOp 0)
  evaluate a (starts 0) (stops 0)

theorem compiledTyped (Γ : Env) : Judges Γ compiled (selectedType 0) := by
  have h : Judges Γ concludeOp (concludeType 0) := concludeReady.closed 0 Γ
  have t := ((((h.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .join)
  have v := (((t.app (.basic .leSelf)).app (.basic .orderUnique)).app
    (lowerTyped Γ)).app (upperTyped Γ)
  exact (v.app (startsTyped Γ)).app (stopsTyped Γ)

def finish (d u : Form) :=
  arr (detection I lo hi meet d) (all (two d hi lo) fun x =>
    arr (throughMiddle I lo hi u low high x)
      (eq (first I meet same u) (last I meet same u)))

def actual := Expr.bind .lam Input.d (.bind .lam (through I meet (free 0) 1)
  (evaluate (evaluate (evaluate compiled (.var 1) (.var 0)) (.basic .joinAbsorb) (low 0))
    (high 0) (idAt 0)))
def actualType := all (domain I) fun d => all (through I meet d) (finish d)

theorem pathTyped (Γ : Env) : Judges Γ actual (actualType 0) := by
  let a := through I meet (free 0) 1
  let Δ := (Γ.bind Input.d).bind a
  have ha : Judges (Γ.bind Input.d) a (.univ 0) :=
    ofOld (g:=[Input.d]) (TT.checked 120 rfl) (Extends.empty.bind _)
  have k := (compiledTyped Δ).app ((Judges.here (Γ:=Γ) (a:=Input.d)).wk a)
  have f := (k.app (Judges.here (Γ:=Γ.bind Input.d) (a:=a))).app (.basic .joinAbsorb)
  exact .lam (Input.dTyped Γ) (.lam ha (((f.app (.basic .botLe)).app (.basic .leTop)).app
    (identityAt Δ)))

end RSTT.FlatParameters.Derivation.Promotion.Interpolation
