import FlatParameters.SliceComputation

/-! Open terms on the actual diagram variable. -/

open RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Directed RSTT.LICS.Mode

variable {Γ : Env} {p c d i x u v : Expr}

/-- The start of the specified edge recovers the original element. -/
example (hc : Judges Γ c (.univ 0)) (hd : Judges Γ d (c.fn cat))
    (hx : Judges Γ x (total c d)) :
    Judges Γ (start (sectionAt c d x lo)) (total c d) ∧
      Conv (start (sectionAt c d x lo)) x :=
  ⟨startTyped (sectionTyped hc hd hx (.basic .lo)), startEdge _ _ _ _⟩

/-- At one the distinguished edge computes to the first projection
of the original dependent pair. -/
example (hc : Judges Γ c (.univ 0)) (hd : Judges Γ d (c.fn cat))
    (hx : Judges Γ x (total c d)) :
    Judges Γ (finish (sectionAt c d x hi)) c ∧
      Conv (finish (sectionAt c d x hi)) (.one .fst x) :=
  ⟨finishTyped (sectionTyped hc hd hx (.basic .hi)), (finishEdge _ _ _ _).trans .beta⟩

/-- The terminal identification retained by the slice is ua of the
particular equivalence just computed. -/
example (hc : Judges Γ c (.univ 0)) (hd : Judges Γ d (c.fn cat)) :
    Judges Γ (inSlice c d) (slice c) ∧ Conv (.one .snd (inSlice c d)) (phi c d) ∧
      Judges Γ (counitPath (.two .ua (family c d hi) c) (atEnd true c d))
        (.two .ident (.two .app (idToEquiv 0 (family c d hi) c) (phi c d)) (atEnd true c d)) :=
  ⟨inSliceTyped hc hd, computes _ _, phiComputes hc hd⟩

/-- Under the stated criteria the map to Cat/C decodes on arbitrary
diagram and interval arguments to the same gluing expression. -/
example (hp : Judges (Γ.lock flat) p cat) (hu : Judges Γ u SubtypeTest.comparison)
    (hv : Judges Γ v (.one .flat (tests (.one .fst p))))
    (hd : Judges Γ d ((Expr.one .fst p).fn cat)) (hi : Judges Γ i I) :
    Judges Γ (.two .app (fromTests p u v) d) (sliceOf p) ∧
    Judges Γ (reads (.one .fst p) d (name (.one .fst p) v) i)
      (.two .ident (.one .fst (.two .app (.one .fst (.two .app (fromTests p u v) d)) i))
        (family (.one .fst p) d i)) :=
  ⟨(fromTestsTyped hp hu hv).applyFn hd, readsFromTests hp hu hv hd hi⟩
