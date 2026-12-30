import FlatParameters.PropProduct

/-! A second reading of the suppressed universe subscripts in Lemma 10.
Taking both predicates in HProp (i+1) keeps the codomain fixed. -/
namespace RSTT.FlatParameters.HProp
open TT LICS.Mode Transpose
variable {Γ : Env} {x y f : Expr} {i : Nat}

def abstractCommon (i n : Nat) (x y f : Expr) :=
  FlatPi.lam (x.fn y) (comparison i n (x.wk 0) (y.wk 0) (f.wk 0) (.var 0))

theorem sub_abstractCommon (s : Sub) (i n : Nat) (x y f : Expr) :
    sub s (abstractCommon i n x y f) =
      abstractCommon i n (sub s x) (sub s y) (sub s f) := by
  simp only [abstractCommon,FlatPi.sub_lam,sub_fn,HProp.sub_comparison,sub_wk]; rfl

theorem commonBeta (i n : Nat) (x y f h : Expr) :
    Conv (FlatPi.app (abstractCommon i n x y f) h) (comparison i n x y f h) := by
  apply Conv.trans (FlatPi.beta _ _ _)
  rw [← sub_replace, HProp.sub_comparison]
  simp only [sub_replace, Expr.sub_wk]
  exact .refl _

theorem abstractCommonTyped (n : Nat) (hx : Judges (Γ.lock flat) x (.univ i))
    (hy : Judges (Γ.lock flat) y (.univ i))
    (hf : Judges (Γ.lock flat) f ((cubes n y).fn (code i))) :
    Judges Γ (abstractCommon i n x y f) (allNames n x y f (lifted i n y f)) := by
  let a := x.fn y
  refine FlatPi.lamTyped (hx.fn hy) (atNameTyped hx n hf (liftedTyped n hy hf)) ?_
  rw [atName, wk_subst (lifted _ _ _ _),sub_lifted,← wk_subst,← wk_subst]
  exact comparisonTyped n (hx.wkLock a flat) (hy.wkLock a flat)
    (locked n hf a) (top Γ x y)

theorem commonLemma10 (n : Nat) (hx : Judges (Γ.lock flat) x (.univ (i+1)))
    (hf : Judges (Γ.lock flat) f ((cubes n (.univ i)).fn (code (i+1)))) :
    Judges (Γ.lock flat) (lifted (i+1) n (.univ i) f) ((Expr.univ i).fn (code (i+1))) ∧
    Judges Γ (abstractCommon (i+1) n x (.univ i) f)
      (allNames n x (.univ i) f (lifted (i+1) n (.univ i) f)) :=
  ⟨liftedTyped n (.typeU i) hf, abstractCommonTyped n hx (.typeU i) hf⟩

end RSTT.FlatParameters.HProp
