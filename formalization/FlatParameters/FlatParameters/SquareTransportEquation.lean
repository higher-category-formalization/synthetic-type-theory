import FlatParameters.SquareTransportValue

/-! The endpoints in the transport formula compute to the same corners of the given square. -/
namespace RSTT.FlatParameters.Derivation.SquareTransport
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

variable {Γ : Env} {x a w q z : Expr}
def I := Expr.basic .interval
def along (q : Expr) := Expr.bind .lam I (evaluate (q.wk 0) (.var 0) (.var 0))
def lower (q : Expr) := Expr.bind .lam I (evaluate (q.wk 0) (.var 0) start)
def corner (a q i j : Expr) := Expr.two .app a (evaluate q i j)
def compare (w q z : Expr) :=
  Expr.two .ident (endpoint w (along q) z)
    (endpoint w (.two .app q finish) (endpoint w (lower q) z))
def formula (a w q : Expr) := Expr.bind .pi (corner a q start start)
  (compare (w.wk 0) (q.wk 0) (.var 0))

theorem sub_along (s : Sub) (q : Expr) : sub s (along q) = along (sub s q) := by
  simp only [along,sub,I,evaluate,sub_wk]; rfl
theorem sub_lower (s : Sub) (q : Expr) : sub s (lower q) = lower (sub s q) := by
  simp only [lower,sub,I,start,evaluate,sub_wk]; rfl
theorem sub_compare (s : Sub) (w q z : Expr) :
    sub s (compare w q z) = compare (sub s w) (sub s q) (sub s z) := by
  simp only [compare,sub,sub_endpoint,sub_along,sub_lower,finish]
theorem sub_formula (s : Sub) (a w q : Expr) :
    sub s (formula a w q) = formula (sub s a) (sub s w) (sub s q) := by
  simp only [formula,corner,sub,sub_compare,sub_wk,evaluate,start]; rfl

theorem alongBeta (q j : Expr) : Conv (.two .app (along q) j) (evaluate q j j) := by
  apply Conv.trans .beta
  simp only [evaluate,Expr.subst,Expr.sub_wk]; exact .refl _
theorem lowerBeta (q j : Expr) : Conv (.two .app (lower q) j) (evaluate q j start) := by
  apply Conv.trans .beta
  simp only [evaluate,Expr.subst,Expr.sub_wk,start]; exact .refl _

theorem alongTyped (hq : Judges Γ q x.power.power) : Judges Γ (along q) x.power := by
  have v := hq.wk I
  rw [wk_power,wk_power] at v
  exact .lam (.basic .interval) ((v.applyFn .here).applyFn .here)
theorem lowerTyped (hq : Judges Γ q x.power.power) : Judges Γ (lower q) x.power := by
  have v := hq.wk I
  rw [wk_power,wk_power] at v
  exact .lam (.basic .interval) ((v.applyFn .here).applyFn (.basic .lo))

variable (ha : Judges Γ a (x.fn (.univ 0))) (hw : Judges Γ w (Categories.coherent x a))
    (hq : Judges Γ q x.power.power)
include ha hw hq
theorem compareTyped (hz : Judges Γ z (corner a q start start)) :
    Judges Γ (compare w q z) (.univ 0) := by
  have u := alongTyped hq
  have v := lowerTyped hq
  have r := hq.applyFn (.basic .hi)
  have e := ha.applyFn (r.applyFn (.basic .hi))
  have s := hz.conv (ha.applyFn (u.applyFn (.basic .lo)))
    (.two (.refl _) (alongBeta _ _).symm)
  have t := hz.conv (ha.applyFn (v.applyFn (.basic .lo)))
    (.two (.refl _) (lowerBeta _ _).symm)
  have d := (endpointTyped ha hw u s).conv e (.two (.refl _) (alongBeta _ _))
  have l := (endpointTyped ha hw v t).conv (ha.applyFn (r.applyFn (.basic .lo)))
    (.two (.refl _) (lowerBeta _ _))
  exact .ident e d (endpointTyped ha hw r l)

theorem formulaTyped : Judges Γ (formula a w q) (.univ 0) := by
  let d := corner a q start start
  have t := hw.wk d
  rw [wk_subst (Categories.coherent _ _),Glue36.Applied.subCoherent,← wk_subst,← wk_subst] at t
  have k := hq.wk d
  rw [wk_power,wk_power] at k
  exact .pi (ha.applyFn ((hq.applyFn (.basic .lo)).applyFn (.basic .lo)))
    (compareTyped (ha.wkFn d) t k .here)
end RSTT.FlatParameters.Derivation.SquareTransport
