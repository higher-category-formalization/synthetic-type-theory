import FlatParameters.VertexLine

/-! The three interval observations on the comparison display.
Pointwise inequalities at flat data are obtained by evaluating
the flat unary rule at the second coordinate of the datum. -/
namespace RSTT.FlatParameters.Probes.Threshold
open TT Derivation.GluingHorn Transpose LICS.Mode Comparison
set_option maxRecDepth 26000
set_option maxHeartbeats 3700000
variable {Γ : Env} {x y z t u v : Expr}

def endValue (x : Expr) := Expr.two .app (.one .fst x) (.basic .hi)
def middle (x : Expr) := Expr.two .app (.one .fst x) (.one .fst (.one .snd x))
def lower (x : Expr) := evaluate (.basic .meet) (endValue x) (.one .fst (.one .snd x))
def firstOrder (x : Expr) := below (lower x) (middle x)
def secondOrder (x : Expr) := below (middle x) (endValue x)
def boundsAt (x : Expr) := Expr.bind .sigma (firstOrder x) ((secondOrder x).wk 0)

theorem endValueTyped (hx : Judges Γ x Unary.base) : Judges Γ (endValue x) eye :=
  (Judges.fst hx : Judges Γ _ (eye.fn eye)).applyFn (.basic .hi)

theorem middleTyped (hx : Judges Γ x Unary.base) : Judges Γ (middle x) eye :=
  (Judges.fst hx : Judges Γ _ (eye.fn eye)).applyFn (.fst (.snd hx))

theorem lowerTyped (hx : Judges Γ x Unary.base) : Judges Γ (lower x) eye :=
  ((Judges.basic .meet).applyFn (endValueTyped hx)).applyFn (.fst (.snd hx))

theorem boundsTyped (hx : Judges Γ x Unary.base) : Judges Γ (boundsAt x) (.univ 0) :=
  .sigma (belowTyped (lowerTyped hx) (middleTyped hx))
    ((belowTyped (middleTyped hx) (endValueTyped hx)).wk _)

theorem packTyped (hx : Judges Γ x Unary.base) (hu : Judges Γ u (firstOrder x))
    (hv : Judges Γ v (secondOrder x)) : Judges Γ (.pack (boundsAt x) u v) (boundsAt x) := by
  refine .pack (boundsTyped hx) hu ?_
  rw [Expr.sub_wk]
  exact hv

theorem rightOrder (hu : Judges Γ u (boundsAt x)) :
    Judges Γ (.one .snd u) (secondOrder x) := by
  have h := Judges.snd hu
  rw [Expr.sub_wk] at h
  exact h

theorem sub_boundsAt (s : Sub) (x : Expr) : sub s (boundsAt x) = boundsAt (sub s x) := by
  simp only [boundsAt,sub,sub_wk,firstOrder,secondOrder,sub_below,lower,middle,endValue,evaluate]

theorem sub_pathAt (s : Sub) (x : Expr) : sub s (pathAt x) = pathAt (sub s x) := by
  rw [pathAt,sub_inst]
  rfl

def datum := Env.empty.bind Unary.base

theorem readAt (hx : Judges Γ x Unary.base) (ht : Judges Γ t (pathAt (.one .fst x))) :
    ∃ z, Judges Γ z (boundsAt x) := by
  have w : Judges datum (.var 0) Unary.base := .here
  have i : Judges datum (.one .fst (.one .snd (.var 0))) eye := .fst (.snd w)
  have u : Judges datum (.bind .lam (pathAt (.one .fst (.var 0)))
      (.two .app (.var 0) (.one .fst (.one .snd (.var 1)))))
      ((pathAt (.one .fst (.var 0))).fn (boundsAt (.var 0))) := by
    have z : Judges datum (pathAt (.one .fst (.var 0))) (.univ 0) := by
      exact .pi (.basic .interval) (.sigma
        (belowTyped (((Judges.basic .meet).applyFn (endValueTyped (w.wk eye))).applyFn .here)
          ((Judges.fst (w.wk eye) : Judges _ _ (eye.fn eye)).applyFn .here))
        ((belowTyped ((Judges.fst (w.wk eye) : Judges _ _ (eye.fn eye)).applyFn .here)
          (endValueTyped (w.wk eye))).wk _))
    exact .lam z ((Judges.here (a:=pathAt (.one .fst (.var 0)))).app (i.wk _))
  have s : SubOK datum Γ (add none x) :=
    extend (a:=Unary.base) (μ:=plain) (start Γ) (by rw [constSub _ (Unary.baseTyped .empty)]; exact hx)
  have k := u.replace s
  rw [sub_fn, sub_pathAt, sub_boundsAt] at k
  exact ⟨_, k.applyFn ht⟩

theorem flatPoint (r : Units Γ) (e : Tests r Triangle.shape)
    (hx : Judges (Γ.lock flat) x Unary.base) :
    ∃ z, Judges Γ z (boundsAt x) := by
  obtain ⟨t,ht⟩ := flatBounds r e (.fst hx)
  exact readAt hx.fromLock ht.fromLock

end RSTT.FlatParameters.Probes.Threshold
