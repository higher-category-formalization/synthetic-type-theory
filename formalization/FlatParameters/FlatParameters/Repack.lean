import FlatParameters.FlatFiberBeta

/-! The path from a pair of projections to the original pair. -/
namespace RSTT.FlatParameters
open TT
variable {Γ : Env} {a b x z : Expr} {i j : Nat}

def repack (w z : Expr) := Expr.pack w (.one .fst z) (.one .snd z)
def repackMotive (w : Expr) := Expr.bind .lam w
  (.two .ident (repack (w.wk 0) (.var 0)) (.var 0))

def repackCase (a b : Expr) := Expr.bind .lam a (.bind .lam b
    (.one .refl (.pack (((Expr.bind .sigma a b).wk 0).wk 0) (.var 1) (.var 0))))

def repackPath (a b z : Expr) := Expr.two .split z (repackCase a b)

theorem repackTyped (hw : Judges Γ (.bind .sigma a b) (.univ i))
    (hz : Judges Γ z (.bind .sigma a b)) :
    Judges Γ (repack (.bind .sigma a b) z) (.bind .sigma a b) :=
  .pack hw (.fst hz) (.snd hz)

theorem repackMotiveTyped (hw : Judges Γ (.bind .sigma a b) (.univ i)) :
    let w := Expr.bind .sigma a b
    Judges Γ (repackMotive w) (w.fn (.univ i)) :=
  .lam hw (.ident (hw.wk _) (repackTyped (hw.wk _) .here) .here)

theorem repackBeta (w z : Expr) :
    Conv (.two .app (repackMotive w) z) (.two .ident (repack w z) z) := by
  apply Conv.trans .beta
  simp only [repack, Expr.subst, Expr.sub_wk]; exact .refl _

theorem repackWk (w : Expr) :
    (repackMotive w).wk 0 = repackMotive (w.wk 0) := by
  rw [wk_subst, wk_subst]
  simp only [repackMotive, repack, sub, sub_wk]; rfl

theorem bodyAtSecond (b : Expr) :
    Expr.subst 0 (.var 1) (Expr.wk 1 (Expr.wk 1 b)) = b.wk 0 := by
  have h (t : Expr) : Expr.wk 1 t = rename (up Nat.succ) t := by
    have k : insertAt 1 = up Nat.succ := by funext i; cases i <;> simp [insertAt,up]
    rw [← rename_insert,k]
  rw [h,h, ← sub_replace, ren_ren, ren_sub, wk_subst]
  apply congrArg (fun z => sub z b)
  funext i
  cases i <;> simp [up,replaceAt]

theorem repackCaseTyped (ha : Judges Γ a (.univ i)) (hb : Judges (Γ.bind a) b (.univ j)) :
    Judges Γ (repackCase a b) (splitType a b (repackMotive (.bind .sigma a b))) := by
  let w := Expr.bind .sigma a b
  have hw := Judges.sigma ha hb
  have v := ((repackMotiveTyped hw).wkFn a).wkFn b
  have k : Judges ((Γ.bind a).bind b)
      (.pack ((w.wk 0).wk 0) (.var 1) (.var 0)) ((w.wk 0).wk 0) := by
    refine Judges.pack ((hw.wk a).wk b) ((Judges.here (a:=a)).wk b) ?_
    change Judges _ _ (Expr.subst 0 (.var 1) (Expr.wk 1 (Expr.wk 1 b)))
    rw [bodyAtSecond]; exact .here
  refine Judges.lam ha (.lam hb (Judges.conv (.refl k) (v.applyFn k) ?_))
  rw [repackWk, repackWk]
  exact Conv.symm ((repackBeta _ _).trans (.two (.pack (.refl _) .fst .snd) (.refl _)))

theorem repackPathTyped (ha : Judges Γ a (.univ i)) (hb : Judges (Γ.bind a) b (.univ j))
    (hz : Judges Γ z (.bind .sigma a b)) :
    Judges Γ (repackPath a b z) (.two .ident (repack (.bind .sigma a b) z) z) := by
  have hw := Judges.sigma ha hb
  exact (Judges.split hz (repackMotiveTyped hw) (repackCaseTyped ha hb)).conv
    (.ident hw (repackTyped hw hz) hz) (repackBeta _ _)

end RSTT.FlatParameters
