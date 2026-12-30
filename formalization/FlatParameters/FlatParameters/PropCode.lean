import FlatParameters.PathContraction

/-! The actual HProp code is a dependent sum of a type and the
contractibility witnesses for all its path spaces. -/
namespace RSTT.FlatParameters.HProp
open TT
variable {Γ : Env} {a y p c f u : Expr} {i j : Nat}

def code (i : Nat) := Expr.bind .sigma (.univ i) (isProp (.var 0))
def values (y f : Expr) := Expr.bind .lam y (.one .fst (Display.eval f))
def proof (y f : Expr) := Expr.bind .lam y
  (weaken (.one .fst (Display.eval f)) (.one .snd (Display.eval f)))
def combine (i : Nat) (y p c : Expr) := Expr.bind .lam y
  (.pack (code i) (Display.eval p) (strengthen i (Display.eval p) (Display.eval c)))

theorem sub_code (s : Sub) (i : Nat) : sub s (code i) = code i := by
  simp only [code,sub,sub_isProp]; rfl

theorem wk_code (i : Nat) : (code i).wk 0 = code i := by rw [wk_subst, sub_code]

theorem sub_values (s : Sub) (y f : Expr) :
    sub s (values y f) = values (sub s y) (sub s f) := by
  simp only [values,Display.eval,sub,sub_wk]; rfl

theorem sub_proof (s : Sub) (y f : Expr) :
    sub s (proof y f) = proof (sub s y) (sub s f) := by
  simp only [proof,Display.eval,sub_weaken,sub,sub_wk]; rfl

theorem sub_combine (s : Sub) (i : Nat) (y p c : Expr) :
    sub s (combine i y p c) = combine i (sub s y) (sub s p) (sub s c) := by
  simp only [combine,Display.eval,sub_code,sub_strengthen,sub,sub_wk]; rfl

theorem wk_values (y f : Expr) : (values y f).wk 0 = values (y.wk 0) (f.wk 0) := by
  simp only [wk_subst,sub_values]

theorem wk_combine (i : Nat) (y p c : Expr) :
    (combine i y p c).wk 0 = combine i (y.wk 0) (p.wk 0) (c.wk 0) := by
  simp only [wk_subst,sub_combine]

theorem codeTyped (Γ : Env) (i : Nat) : Judges Γ (code i) (.univ (i+1)) := by
  have k := Judges.sigma (Judges.typeU (g:=Γ) i)
    (isPropTyped (Judges.here (a:=.univ i)))
  rw [Nat.max_eq_left (Nat.le_succ _)] at k
  exact k

theorem isPropSubst (a : Expr) : Expr.subst 0 a (isProp (.var 0)) = isProp a := by
  rw [← sub_replace, sub_isProp]; rfl

theorem pack (ha : Judges Γ a (.univ i)) (hc : Judges Γ c (Test.prop a)) :
    Judges Γ (.pack (code i) a (strengthen i a c)) (code i) := by
  refine .pack (codeTyped _ _) ha ?_
  rw [isPropSubst]
  exact strengthenTyped ha hc

theorem unpack (hu : Judges Γ u (code i)) :
    Judges Γ (weaken (.one .fst u) (.one .snd u)) (Test.prop (.one .fst u)) := by
  have k := Judges.snd hu
  rw [isPropSubst] at k
  exact weakenTyped (.fst hu) k

theorem wkFn (hf : Judges Γ f (y.fn (code i))) (a : Expr) :
    Judges (Γ.bind a) (f.wk 0) ((y.wk 0).fn (code i)) := by
  have v := hf.wkFn a
  rw [wk_code] at v
  exact v

theorem valuesBeta (y f t : Expr) :
    Conv (.two .app (values y f) t) (.one .fst (.two .app f t)) := by
  apply Conv.trans .beta
  rw [Expr.subst, Display.evalBeta]; exact .refl _

theorem combineBeta (i : Nat) (y p c t : Expr) :
    Conv (.one .fst (.two .app (combine i y p c) t)) (.two .app p t) := by
  apply Conv.trans (.one .beta)
  rw [Expr.subst, Display.evalBeta]
  exact .fst

theorem valuesTyped (hy : Judges Γ y (.univ j)) (hf : Judges Γ f (y.fn (code i))) :
    Judges Γ (values y f) (y.fn (.univ i)) :=
  .lam hy (.fst ((wkFn hf y).applyFn .here))

theorem proofTyped (hy : Judges Γ y (.univ j)) (hf : Judges Γ f (y.fn (code i))) :
    Judges Γ (proof y f) (Test.pointwise y (values y f)) := by
  have k := (wkFn hf y).applyFn .here
  have t := Test.propTyped (Display.evalTyped (valuesTyped hy hf))
  refine .lam hy ((unpack k).conv t (Test.propCongr ?_))
  rw [Display.eval,wk_values]
  exact (valuesBeta _ _ _).symm

theorem combineTyped (hy : Judges Γ y (.univ j)) (hp : Judges Γ p (y.fn (.univ i)))
    (hc : Judges Γ c (Test.pointwise y p)) :
    Judges Γ (combine i y p c) (y.fn (code i)) := by
  rw [Expr.fn, wk_code]
  exact .lam hy (pack (Display.evalTyped hp) (Test.pointAt (Test.wkPointwise hc y) .here))

end RSTT.FlatParameters.HProp
