import FlatParameters.GluingCoherence

/-! Check the original square, triangle and line interfaces. -/
open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Directed
open RSTT.FlatParameters.Derivation.GluingHorn
open LICS.Mode

variable {Γ : Env} {p v w u d i : Expr}

example (hp : Judges Γ p TT.cat) (hv : Judges Γ v (unary 0)) :
    Judges Γ (innerProof p v)
      (Categories.inner (product (.one .fst p)) (familyOn (.one .fst p))) :=
  pointInner hp hv

example (hp : Judges Γ p TT.cat) (hv : Judges Γ v (unary 0)) :
    let x := product (.one .fst p)
    let h := familyOn (.one .fst p)
    Judges Γ (Triangle.promote x h (innerProof p v)) (Triangle.inner x h) :=
  Triangle.promoteTyped (productTyped (.fst hp)) (familyOnTyped (.fst hp)) (pointInner hp hv)

example (hp : Judges (Γ.lock flat) p TT.cat)
    (hu : Judges Γ u SubtypeTest.comparison)
    (hv : Judges (Γ.lock flat) v (unary 0))
    (hw : Judges (Γ.lock flat) w
      (Categories.coherent (product (.one .fst p)) (familyOn (.one .fst p)))) :
    Judges Γ (fromCoherent p u v w) (((Expr.one .fst p).fn TT.cat).fn (sliceOf p)) :=
  fromCoherentTyped hp hu hv hw

example (hp : Judges (Γ.lock flat) p TT.cat)
    (hu : Judges Γ u SubtypeTest.comparison)
    (hv : Judges (Γ.lock flat) v (unary 0))
    (hw : Judges (Γ.lock flat) w (coherentTest (.one .fst p)))
    (hd : Judges Γ d ((Expr.one .fst p).fn TT.cat)) (hi : Judges Γ i I) :
    Judges Γ (reads (.one .fst p) d (name (.one .fst p)
      (.one .introFlat (insertPoints p (addInner p v w)))) i)
      (.two .ident (.one .fst (.two .app (.one .fst (.two .app (fromCoherent p u v w) d)) i))
        (family (.one .fst p) d i)) :=
  readsFromCoherent hp hu hv hw hd hi
