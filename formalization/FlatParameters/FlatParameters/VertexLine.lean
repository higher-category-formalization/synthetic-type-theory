import FlatParameters.VertexTriangle

/-! Order between flat maps on the whole interval is detected at
the two endpoints. Each comparison uses the same triangle tests. -/
namespace RSTT.FlatParameters.Probes.Threshold
open TT LICS.Mode Points Comparison
set_option maxRecDepth 26000
set_option maxHeartbeats 3700000
variable {Γ : Env} {x i f g : Expr}

theorem botLe (hx : Judges Γ x eye) :
    Judges Γ (.two .app (.basic .botLe) x) (below (.basic .lo) x) := by
  have w : Judges (span 1) (.two .app (.basic .botLe) (.var 0))
      (below (.basic .lo) (.var 0)) :=
    (Judges.basic .botLe).app (coordinate (by decide))
  have k := w.replace (extendAt (start Γ) hx)
  rw [sub_below] at k
  exact k

theorem leTop (hx : Judges Γ x eye) :
    Judges Γ (.two .app (.basic .leTop) x) (below x (.basic .hi)) := by
  have w : Judges (span 1) (.two .app (.basic .leTop) (.var 0))
      (below (.var 0) (.basic .hi)) :=
    (Judges.basic .leTop).app (coordinate (by decide))
  have k := w.replace (extendAt (start Γ) hx)
  rw [sub_below] at k
  exact k

theorem leSelf (hx : Judges Γ x eye) :
    Judges Γ (.two .app (.basic .leSelf) x) (below x x) := by
  have w : Judges (span 1) (.two .app (.basic .leSelf) (.var 0))
      (below (.var 0) (.var 0)) :=
    (Judges.basic .leSelf).app (coordinate (by decide))
  have k := w.replace (extendAt (start Γ) hx)
  rw [sub_below] at k
  exact k

theorem edgeDetection (units : Units Γ) (e : Tests units Triangle.shape)
    (hf : Judges (Γ.lock flat) f (eye.fn eye)) (hg : Judges (Γ.lock flat) g (eye.fn eye))
    (h0 : ∃ z, Judges Γ z (below (.two .app f (.basic .lo)) (.two .app g (.basic .lo))))
    (h1 : ∃ z, Judges Γ z (below (.two .app f (.basic .hi)) (.two .app g (.basic .hi))))
    (hi : Judges Γ i eye) :
    ∃ z, Judges Γ z (below (.two .app f i) (.two .app g i)) := by
  have b : Judges Γ (.basic .lo) eye := .basic .lo
  have a : Judges Γ (.basic .hi) eye := .basic .hi
  have l := hf.fromLock.applyFn hi
  have r := hg.fromLock.applyFn hi
  have p : Point Γ [i] := by
    intro x h
    obtain rfl : x = i := List.mem_singleton.mp h
    exact hi
  have dm := triangleTyped hi hi (leSelf hi)
  have ab := triangleTyped a b (botLe a)
  have aa := triangleTyped a a (leSelf a)
  have bb := triangleTyped b b (leSelf b)
  have ai := triangleTyped a hi (leTop hi)
  have ib := triangleTyped hi b (botLe hi)
  have f0 := hf.fromLock.applyFn b
  have g0 := hg.fromLock.applyFn b
  have f1 := hf.fromLock.applyFn a
  have g1 := hg.fromLock.applyFn a
  refine vertexDetection units l r p ⟨⟨?_⟩, ⟨?_⟩⟩
  · exact ⟨_,_, f0,g0,h0,
      sample (southTyped hf) dm ab (pairTyped l hi) (pairTyped f0 a)
        (southBeta ..) (southBeta ..),
      sample (southTyped hg) bb ai (pairTyped g0 b) (pairTyped r a)
        (southBeta ..) (southBeta ..), e,e⟩
  · exact ⟨_,_, f1,g1,h1,
      sample (northTyped hf) ib aa (pairTyped l b) (pairTyped f1 a)
        (northBeta ..) (northBeta ..),
      sample (northTyped hg) ab dm (pairTyped g1 b) (pairTyped r hi)
        (northBeta ..) (northBeta ..), e,e⟩

end RSTT.FlatParameters.Probes.Threshold
