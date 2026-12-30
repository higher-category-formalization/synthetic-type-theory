import FlatParameters.CategorySlice

/-! Substitution and computation of the slice construction, including
the code path and its underlying comparison at every interval point. -/

namespace RSTT.FlatParameters.Directed
open TT LICS.Mode
set_option maxRecDepth 22000
set_option maxHeartbeats 2100000

theorem sub_lineOf (s : Sub) (c d n : Expr) :
    sub s (lineOf c d n) = lineOf (sub s c) (sub s d) (sub s n) := by
  simp only [lineOf,sub,sub_codeAt,sub_wk]; rfl

theorem sub_reads (s : Sub) (c d n i : Expr) :
    sub s (reads c d n i) = reads (sub s c) (sub s d) (sub s n) (sub s i) := by
  simp only [reads,evAt,sub,sub_fn,sub_product,sub_wk,sub_pointAt]; rfl

theorem sub_endPath (s : Sub) (c d n : Expr) :
    sub s (endPath c d n) = endPath (sub s c) (sub s d) (sub s n) := by
  simp only [endPath,concat_sub,sub,sub_codeAt,sub_family,sub_reads,sub_phi]

theorem sub_codePath (s : Sub) (p d n h : Expr) :
    sub s (codePath p d n h) = codePath (sub s p) (sub s d) (sub s n) (sub s h) := by
  simp only [codePath,path,evaluate,sub,sub_codeAt,sub_endPath,constSub s (pathRule .empty)]

theorem sub_atDiagram (s : Sub) (p d n h : Expr) :
    sub s (atDiagram p d n h) = atDiagram (sub s p) (sub s d) (sub s n) (sub s h) := by
  simp only [atDiagram,sub,sub_sliceOf,sub_lineOf,sub_codePath]

theorem sub_assemble (s : Sub) (p n h : Expr) :
    sub s (assemble p n h) = assemble (sub s p) (sub s n) (sub s h) := by
  simp only [assemble,sub,sub_fn,sub_atDiagram,sub_wk,
    constSub s (Categories.categoryTyped .empty)]; rfl

theorem beta_assemble (p n h d : Expr) :
    Conv (.two .app (assemble p n h) d) (atDiagram p d n h) := by
  refine Conv.trans .beta ?_
  rw [← sub_replace,sub_atDiagram]
  simp only [sub_replace,Expr.sub_wk]
  exact .refl _

theorem beta_line (p n h d i : Expr) :
    Conv (.two .app (.one .fst (.two .app (assemble p n h) d)) i)
      (codeAt (.one .fst p) d n i) :=
  .trans (.two (.one (beta_assemble _ _ _ _)) (.refl _))
    (.trans (.two .fst (.refl _)) (lineOfBeta _ _ _ _))

theorem beta_codePath (p n h d : Expr) :
    Conv (.one .snd (.two .app (assemble p n h) d)) (codePath p d n h) :=
  .trans (.one (beta_assemble _ _ _ _)) .snd

variable {Γ : Env} {p d n h u v i : Expr}

theorem readsAssembled (hp : Judges Γ p TT.cat) (hn : Judges Γ n (names (.one .fst p)))
    (hh : Judges Γ h SubtypeTest.subobject) (hd : Judges Γ d ((Expr.one .fst p).fn TT.cat))
    (hi : Judges Γ i I) :
    Judges Γ (reads (.one .fst p) d n i)
      (.two .ident (.one .fst (.two .app (.one .fst (.two .app (assemble p n h) d)) i))
        (family (.one .fst p) d i)) := by
  have q := (Judges.fst ((assembleTyped hp hn hh).applyFn hd)).applyFn hi
  exact (readsTyped (.fst hp) hd hn hi).conv
    (.ident (.typeU 0) (.fst q) (familyTyped (.fst hp) hd hi))
    (.two (.one (beta_line _ _ _ _ _).symm) (.refl _))

theorem readsFromTests (hp : Judges (Γ.lock flat) p TT.cat)
    (hu : Judges Γ u SubtypeTest.comparison)
    (hv : Judges Γ v (.one .flat (tests (.one .fst p))))
    (hd : Judges Γ d ((Expr.one .fst p).fn TT.cat)) (hi : Judges Γ i I) :
    Judges Γ (reads (.one .fst p) d (name (.one .fst p) v) i)
      (.two .ident (.one .fst (.two .app (.one .fst (.two .app (fromTests p u v) d)) i))
        (family (.one .fst p) d i)) :=
  readsAssembled hp.fromLock (nameTyped (.fst hp) hv) (SubtypeTest.subtype hu) hd hi

end RSTT.FlatParameters.Directed
