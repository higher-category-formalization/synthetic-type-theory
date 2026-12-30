import FlatParameters.UnaryBranch

/-! Use the A7 comparisons for *two* types. The source unit
needs only surjectivity and the target unit only reflection of
paths. All other calculations take place in the flat lock. -/
namespace RSTT.FlatParameters.Probes
open TT LICS.Mode Detection
set_option maxRecDepth 20000
set_option maxHeartbeats 2700000
variable {Γ : Env} {a b x y f e p s t m u v k l c d q r : Expr}

def comparison (x a b f : Expr) := flatTest (x.fn a) (x.fn b) (post x a f)

theorem comparisonTyped (hx : Judges (Γ.lock flat) x (.univ 0))
    (ha : Judges (Γ.lock flat) a (.univ 0)) (hb : Judges (Γ.lock flat) b (.univ 0))
    (hf : Judges (Γ.lock flat) f (a.fn b)) :
    Judges Γ (comparison x a b f) (.univ 0) :=
  flatTestTyped (hx.fn ha) (hx.fn hb) (hx.post ha hf)

theorem flatLift (ha : Judges (Γ.lock flat) a (.univ 0))
    (hb : Judges (Γ.lock flat) b (.univ 0)) (hf : Judges (Γ.lock flat) f (a.fn b))
    (he : Judges (Γ.lock flat) e (flatTest a b f)) (hy : Judges (Γ.lock flat) y b) :
    ∃ z, Judges (Γ.lock flat) z (fiber a f y) := by
  have w := Judges.fst (contracts he (.introFlat hy.again))
  exact ⟨_, .out (FlatFiber.backAtTyped ha.again hb.again hf.again hy.again w)⟩

theorem reflectPath (ha : Judges (Γ.lock flat) a (.univ 0))
    (hb : Judges (Γ.lock flat) b (.univ 0)) (hf : Judges (Γ.lock flat) f (a.fn b))
    (he : Judges (Γ.lock flat) e (flatTest a b f))
    (hx : Judges (Γ.lock flat) x a) (hy : Judges (Γ.lock flat) y a)
    (hp : Judges (Γ.lock flat) p (.two .ident (.two .app f x) (.two .app f y))) :
    ∃ z, Judges (Γ.lock flat) z (.two .ident x y) := by
  have h := boxPath hb.again (hf.applyFn hx).again (hf.applyFn hy).again hp.again
  have fx := (Judges.mapFlat hf.again).applyFn (.introFlat hx.again)
  have fy := (Judges.mapFlat hf.again).applyFn (.introFlat hy.again)
  have z := h.conv (.ident (.flat hb.again) fx fy) (.two Conv.mapFlat.symm Conv.mapFlat.symm)
  have w := Image.pullTyped (.flat ha.again) (.flat hb.again) (.mapFlat hf.again) he
    (.introFlat hx.again) (.introFlat hy.again) z
  exact ⟨_, unboxPath ha.again hx.again hy.again w⟩

def commuting (a k u v m : Expr) := Expr.two .ident (after a k u) (after a v m)
def retraction (b k l v : Expr) := Expr.two .ident (after b k l) v

section
variable (hx : Judges Γ x (.univ 0)) (ha : Judges Γ a (.univ 0))
    (hb : Judges Γ b (.univ 0)) (hs : Judges Γ s (.univ 0)) (ht : Judges Γ t (.univ 0))
    (hm : Judges Γ m (a.fn b)) (hu : Judges Γ u (a.fn s)) (hv : Judges Γ v (b.fn t))
    (hk : Judges Γ k (s.fn t)) (hl : Judges Γ l (b.fn s))
include hx ha hb hs ht hm hu hv hk hl

theorem chase (hc : Judges Γ c (commuting a k u v m)) (hd : Judges Γ d (retraction b k l v))
    (hq : Judges Γ q (x.fn b)) (hr : Judges Γ r (x.fn a))
    (hp : Judges Γ p (.two .ident (.two .app (post x a u) r) (after x l q))) :
    ∃ z, Judges Γ z (.two .ident (.two .app (post x b v) (after x m r))
      (.two .app (post x b v) q)) := by
  have w := hx.fn ht
  have z₁ := (hx.pre ha ht hr).ap (ha.after hk hu) (ha.after hv hm) hc
  have z₂ := (hx.post hs hk).ap ((hx.post ha hu).applyFn hr) (hx.after hl hq) hp
  have z₃ := (hx.pre hb ht hq).ap (hb.after hk hl) hv hd
  have p₁ := hx.after hv (hx.after hm hr)
  have p₂ := hx.after hk (hx.after hu hr)
  have p₃ := hx.after hk (hx.after hl hq)
  have p₄ := hx.after hv hq
  have r₁ := z₁.conv (.ident w p₂ p₁)
    (.two ((preBeta _ _ _ _ _).trans (afterAssoc _ _ _ _ _))
      ((preBeta _ _ _ _ _).trans (afterAssoc _ _ _ _ _)))
  have r₂ := z₂.conv (.ident w p₂ p₃)
    (.two ((postBeta _ _ _ _).trans (afterCongr _ (.refl _) (postBeta _ _ _ _)))
      (postBeta _ _ _ _))
  have r₃ := z₃.conv (.ident w p₃ p₄)
    (.two ((preBeta _ _ _ _ _).trans (afterAssoc _ _ _ _ _)) (preBeta _ _ _ _ _))
  have z := w.concat p₁ p₂ p₄ (w.reverse p₂ p₁ r₁) (w.concat p₂ p₃ p₄ r₂ r₃)
  have t₁ := (hx.post hb hv).applyFn (hx.after hm hr)
  have t₂ := (hx.post hb hv).applyFn hq
  exact ⟨_, z.conv (.ident w t₁ t₂)
    (.two (postBeta _ _ _ _).symm (postBeta _ _ _ _).symm)⟩
end

/-- The two comparison inputs are exactly flat postcomposition
by the units. For A7, instantiate x with a simplex. -/
theorem liftAgainst
    (hx : Judges (Γ.lock flat) x (.univ 0)) (ha : Judges (Γ.lock flat) a (.univ 0))
    (hb : Judges (Γ.lock flat) b (.univ 0)) (hs : Judges (Γ.lock flat) s (.univ 0))
    (ht : Judges (Γ.lock flat) t (.univ 0))
    (hm : Judges (Γ.lock flat) m (a.fn b)) (hu : Judges (Γ.lock flat) u (a.fn s))
    (hv : Judges (Γ.lock flat) v (b.fn t)) (hk : Judges (Γ.lock flat) k (s.fn t))
    (hl : Judges (Γ.lock flat) l (b.fn s))
    (hc : Judges (Γ.lock flat) c (commuting a k u v m))
    (hd : Judges (Γ.lock flat) d (retraction b k l v))
    (e₁ : ∃ z, Judges (Γ.lock flat) z (comparison x a s u))
    (e₂ : ∃ z, Judges (Γ.lock flat) z (comparison x b t v))
    (hq : Judges (Γ.lock flat) q (x.fn b)) :
    ∃ z, Judges (Γ.lock flat) z (fiber (x.fn a) (post x a m) q) := by
  obtain ⟨e,he⟩ := e₁
  obtain ⟨e',he'⟩ := e₂
  obtain ⟨r,hr⟩ := flatLift (hx.fn ha) (hx.fn hs) (hx.post ha hu) he (hx.after hl hq)
  have w := Judges.fst hr
  obtain ⟨p,hp⟩ := chase hx ha hb hs ht hm hu hv hk hl hc hd hq w (pathOfFiber hr)
  obtain ⟨v,hv⟩ := reflectPath (hx.fn hb) (hx.fn ht) (hx.post hb hv) he' (hx.after hm w) hq hp
  have k := hx.post ha hm
  have t := hv.conv (.ident (hx.fn hb) (k.applyFn w) hq) (.two (postBeta _ _ _ _).symm (.refl _))
  exact ⟨_, pairFiber (hx.fn ha) (hx.fn hb) k hq w t⟩

end RSTT.FlatParameters.Probes
