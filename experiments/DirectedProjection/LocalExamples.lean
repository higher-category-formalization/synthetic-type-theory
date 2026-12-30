import FlatParameters.LiftedSlice
import FlatParameters.SliceRealization

/-! Point tests at actual diagrams, then the conditional slice map. -/

open RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Directed RSTT.LICS.Mode

variable {Γ : Env} {p d i u v : Expr}

/-- Both tests hold without a flat assumption on the ambient diagram
or the category. -/
example (hp : Judges Γ p cat) (hd : Judges Γ d ((Expr.one .fst p).fn cat))
    (hi : Judges Γ i I) :
    Judges Γ (.two .app (simProof p) (pointAt (.one .fst p) d i))
      (.two .app Categories.simplicial (family (.one .fst p) d i)) ∧
    Judges Γ (.two .app (rezkProof p) (pointAt (.one .fst p) d i))
      (.two .app Categories.rezk (family (.one .fst p) d i)) := by
  have a := pointAtTyped (.fst hp) hd hi
  have b := familyTyped (.fst hp) hd hi
  exact ⟨(Display.sectionAt (pointSimplicial hp) a).conv
      ((Categories.simplicialTyped Γ).applyFn b) (.two (.refl _) (familyOnBeta _ _ _)),
    (Display.sectionAt (pointComplete hp) a).conv
      ((Categories.rezkTyped Γ).applyFn b) (.two (.refl _) (familyOnBeta _ _ _))⟩

/-- The two remaining diagram tests suffice to name the glued family. -/
example (hp : Judges (Γ.lock flat) p cat)
    (hv : Judges (Γ.lock flat) v (liftingTests (.one .fst p))) :
    Judges Γ (name (.one .fst p) (.one .introFlat (insertPoints p v))) (names (.one .fst p)) :=
  nameTyped (.fst hp) (.introFlat (insertPointsTyped hp hv))

/-- Combine the separate local comparison and the two remaining
diagram tests, and evaluate at an arbitrary parameter. -/
example (hp : Judges (Γ.lock flat) p cat)
    (hu : Judges (Realization.context .empty) u Realization.needed)
    (hv : Judges (Γ.lock flat) v (liftingTests (.one .fst p)))
    (hd : Judges Γ d ((Expr.one .fst p).fn cat)) (hi : Judges Γ i I) :
    let t := fromLifts p (Realization.comparisonProof u) v
    Judges Γ (.two .app t d) (sliceOf p) ∧
    Judges Γ (reads (.one .fst p) d (name (.one .fst p) (.one .introFlat (insertPoints p v))) i)
      (.two .ident (.one .fst (.two .app (.one .fst (.two .app t d)) i))
        (family (.one .fst p) d i)) := by
  have a := Realization.comparison hu Γ
  exact ⟨(fromLiftsTyped hp a hv).applyFn hd, readsFromLifts hp a hv hd hi⟩
