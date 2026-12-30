import FlatParameters.VertexData

/-! Apply interval vertex detection to the two inequalities on
an arbitrary line of comparison data. -/
namespace RSTT.FlatParameters.Probes.Threshold
open TT Derivation.GluingHorn LICS.Mode Comparison
set_option maxRecDepth 26000
set_option maxHeartbeats 3700000
variable {Γ : Env} {x y z t u v i q : Expr}

theorem belowCongr (h : Conv x y) (k : Conv u v) : Conv (below x u) (below y v) :=
  .two (.two (.two (.refl _) h) k) h

def observe (x : Expr → Expr) (q : Expr) :=
  Expr.bind .lam eye (x (Display.eval q))

structure Observation (x : Expr → Expr) : Prop where
  typed : ∀ {Γ : Env} {z : Expr}, Judges Γ z Unary.base → Judges Γ (x z) eye
  beta : ∀ q i, Conv (.two .app (observe x q) i) (x (.two .app q i))

theorem lowerObservation : Observation lower where
  typed := lowerTyped
  beta q i := by
    apply Conv.trans .beta
    simp only [lower,evaluate,endValue,Display.eval,Expr.subst,Expr.sub_wk]
    exact .refl _

theorem middleObservation : Observation middle where
  typed := middleTyped
  beta q i := by
    apply Conv.trans .beta
    simp only [middle,Display.eval,Expr.subst,Expr.sub_wk]
    exact .refl _

theorem endValueObservation : Observation endValue where
  typed := endValueTyped
  beta q i := by
    apply Conv.trans .beta
    simp only [endValue,Display.eval,Expr.subst,Expr.sub_wk]
    exact .refl _

theorem observeTyped {x : Expr → Expr} (h : Observation x)
    (hq : Judges Γ q (eye.fn Unary.base)) :
    Judges Γ (observe x q) (eye.fn eye) :=
  .lam (.basic .interval) (h.typed ((hq.wkFn eye).applyFn .here))

theorem endpointOrder {x y : Expr → Expr}
    (r : Units Γ) (e : Tests r Triangle.shape) (hx : Observation x) (hy : Observation y)
    (hq : Judges (Γ.lock flat) q (eye.fn Unary.base))
    (hi : Judges (Γ.lock flat) i eye)
    (h : ∀ {a b : Expr}, Judges Γ b (boundsAt a) → ∃ z, Judges Γ z (below (x a) (y a))) :
    ∃ z, Judges Γ z (below (.two .app (observe x q) i) (.two .app (observe y q) i)) := by
  obtain ⟨t,ht⟩ := flatPoint r e (hq.applyFn hi)
  obtain ⟨z,hz⟩ := h ht
  exact ⟨_, hz.conv (belowTyped ((observeTyped hx hq).fromLock.applyFn hi.fromLock)
    ((observeTyped hy hq).fromLock.applyFn hi.fromLock))
    (belowCongr (hx.beta _ _).symm (hy.beta _ _).symm)⟩

theorem observeOrder {x y : Expr → Expr}
    (r : Units Γ) (e : Tests r Triangle.shape) (hx : Observation x) (hy : Observation y)
    (hq : Judges (Γ.lock flat) q (eye.fn Unary.base))
    (hi : Judges Γ i eye)
    (h : ∀ {a b : Expr}, Judges Γ b (boundsAt a) → ∃ z, Judges Γ z (below (x a) (y a))) :
    ∃ z, Judges Γ z (below (x (.two .app q i)) (y (.two .app q i))) := by
  have v := hq.fromLock.applyFn hi
  obtain ⟨z,hz⟩ := edgeDetection r e (observeTyped hx hq) (observeTyped hy hq)
    (endpointOrder r e hx hy hq (.basic .lo) h)
    (endpointOrder r e hx hy hq (.basic .hi) h) hi
  exact ⟨_, hz.conv (belowTyped (hx.typed v) (hy.typed v)) (belowCongr (hx.beta _ _) (hy.beta _ _))⟩

theorem lineBounds (r : Units Γ) (e : Tests r Triangle.shape)
    (hq : Judges (Γ.lock flat) q (eye.fn Unary.base))
    (hi : Judges Γ i eye) : ∃ z, Judges Γ z (boundsAt (.two .app q i)) := by
  obtain ⟨u,hu⟩ := observeOrder r e lowerObservation middleObservation hq hi
    (fun h => ⟨_,.fst h⟩)
  obtain ⟨v,hv⟩ := observeOrder r e middleObservation endValueObservation hq hi
    (fun h => ⟨_,rightOrder h⟩)
  exact ⟨_, packTyped (hq.fromLock.applyFn hi) hu hv⟩

end RSTT.FlatParameters.Probes.Threshold
