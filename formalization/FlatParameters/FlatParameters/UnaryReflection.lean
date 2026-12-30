import FlatParameters.UnaryLocality

/-! Only the two unit comparisons for the given shape and one
instance of the universal property of reflection are needed. -/
namespace RSTT.FlatParameters.Probes.Comparison
open TT LICS.Mode
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
variable {Γ : Env} {s t u v c d h x q : Expr}

theorem mapAcross (hs : Judges Γ s (.univ 0)) (ht : Judges Γ t (.univ 0))
    (hu : Judges Γ u (V.fn s)) (hv : Judges Γ v (B.fn t))
    (hc : Judges Γ c (simpAt s)) (hd : Judges Γ d (simpAt t))
    (hh : Judges Γ h (restrict V s u t)) :
    ∃ k l i j, Judges Γ k (s.fn t) ∧ Judges Γ l (B.fn s) ∧
      Judges Γ i (commuting V k u v π) ∧ Judges Γ j (retraction B k l v) := by
  have a := VTyped Γ
  have b := BTyped Γ
  have f := projectionTyped Γ
  have ls := localTyped hs hc
  have lt := localTyped ht hd
  have vf := a.after hv f
  have k := inverseAt hh vf
  have l := inverseAt ls hu
  have β := (rightLaw hh vf).conv (.ident (a.fn ht) (a.after k hu) vf)
    (.two (preBeta _ _ _ _ _) (.refl _))
  have ε := (rightLaw ls hu).conv (.ident (a.fn hs) (a.after l f) hu)
    (.two (preBeta _ _ _ _ _) (.refl _))
  have p := (a.post hs k).ap (a.after l f) hu ε
  have w := b.after k l
  have δ := p.conv (.ident (a.fn ht) (a.after w f) (a.after k hu))
    (.two ((postBeta _ _ _ _).trans (afterAssoc _ _ _ _ _).symm) (postBeta _ _ _ _))
  have e := (a.fn ht).concat (a.after w f) (a.after k hu) vf δ β
  have r := a.pre b ht f
  have z := e.conv (.ident (a.fn ht) (r.applyFn w) (r.applyFn hv))
    (.two (preBeta _ _ _ _ _).symm (preBeta _ _ _ _ _).symm)
  exact ⟨_,_,_,_,k,l,β,Image.pullTyped (b.fn ht) (a.fn ht) r lt w hv z⟩

/-- The part of the reflection data used at the comparison
projection. The underlying calculus has no S constructor. -/
structure Units (Γ : Env) where
  SV : Expr
  SB : Expr
  ηV : Expr
  ηB : Expr
  typedV : Judges (Γ.lock flat) SV (.univ 0)
  typedB : Judges (Γ.lock flat) SB (.univ 0)
  unitV : Judges (Γ.lock flat) ηV (V.fn SV)
  unitB : Judges (Γ.lock flat) ηB (B.fn SB)
  localV : ∃ c, Judges (Γ.lock flat) c (simpAt SV)
  localB : ∃ d, Judges (Γ.lock flat) d (simpAt SB)
  universal : ∃ h, Judges (Γ.lock flat) h (restrict V SV ηV SB)

def Tests (r : Units Γ) (x : Expr) : Prop :=
  (∃ e, Judges (Γ.lock flat) e (comparison x V r.SV r.ηV)) ∧
  (∃ e, Judges (Γ.lock flat) e (comparison x B r.SB r.ηB))

def lift (x q : Expr) := fiber (x.fn V) (post x V π) q

theorem fromTests (r : Units Γ) (hx : Judges (Γ.lock flat) x (.univ 0))
    (e : Tests r x) (hq : Judges (Γ.lock flat) q (x.fn B)) :
    ∃ z, Judges (Γ.lock flat) z (lift x q) := by
  obtain ⟨c,hc⟩ := r.localV
  obtain ⟨d,hd⟩ := r.localB
  obtain ⟨h,hh⟩ := r.universal
  obtain ⟨k,l,i,j,hk,hl,hi,hj⟩ := mapAcross r.typedV r.typedB r.unitV r.unitB hc hd hh
  exact liftAgainst hx (VTyped _) (BTyped _) r.typedV r.typedB (projectionTyped _) r.unitV r.unitB
    hk hl hi hj e.1 e.2 hq

end RSTT.FlatParameters.Probes.Comparison
