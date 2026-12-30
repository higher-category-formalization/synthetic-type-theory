import FlatParameters.DisplayPower

/-! A single test for a family P : Y → U. Take the total space
of pairs in its fibers and the projection to Y. -/
namespace RSTT.FlatParameters.Test
open TT LICS.Mode
variable {Γ : Env} {a b x y p h z u v t : Expr} {i j : Nat}

def prop (a : Expr) := Expr.bind .pi a
  (.bind .pi (a.wk 0) (.two .ident (.var 1) (.var 0)))
def pointwise (y p : Expr) := Expr.bind .pi y (prop (Display.eval p))
def pairType (a : Expr) := Expr.bind .sigma a (a.wk 0)
def double (y p : Expr) := Expr.bind .lam y (pairType (Display.eval p))
def space (y p : Expr) := Display.total y (double y p)
def index (y p : Expr) := Display.fst y (double y p)
def sections (y p : Expr) := Display.sections (space y p) p (index y p)
def test (y p : Expr) := prop (.one .flat (sections y p))

def first (y p : Expr) := Expr.bind .lam (space y p) (.one .fst (.one .snd (.var 0)))
def second (y p : Expr) := Expr.bind .lam (space y p) (.one .snd (.one .snd (.var 0)))
def triple (y p t u v : Expr) :=
  Expr.pack (space y p) t (.pack (pairType (.two .app p t)) u v)

theorem sub_prop (s : Sub) (a : Expr) : sub s (prop a) = prop (sub s a) := by
  simp only [prop, sub, sub_wk]; rfl

theorem sub_double (s : Sub) (y p : Expr) :
    sub s (double y p) = double (sub s y) (sub s p) := by
  simp only [double, Display.eval, pairType, sub, sub_wk]; rfl

theorem sub_space (s : Sub) (y p : Expr) : sub s (space y p) = space (sub s y) (sub s p) := by
  simp only [space, Display.sub_total, sub_double]

theorem sub_index (s : Sub) (y p : Expr) : sub s (index y p) = index (sub s y) (sub s p) := by
  simp only [index, Display.sub_fst, sub_double]

theorem sub_test (s : Sub) (y p : Expr) : sub s (test y p) = test (sub s y) (sub s p) := by
  simp only [test, sections, Display.sub_sections, sub_prop, sub, sub_space, sub_index]

theorem wk_space (y p : Expr) : (space y p).wk 0 = space (y.wk 0) (p.wk 0) := by
  simp only [wk_subst, sub_space]

theorem wk_index (y p : Expr) : (index y p).wk 0 = index (y.wk 0) (p.wk 0) := by
  simp only [wk_subst, sub_index]

theorem wk_test (y p : Expr) : (test y p).wk 0 = test (y.wk 0) (p.wk 0) := by
  simp only [wk_subst, sub_test]

theorem propTyped (ha : Judges Γ a (.univ i)) : Judges Γ (prop a) (.univ i) := by
  have k := Judges.pi ha (Judges.pi (ha.wk a) (.ident ((ha.wk a).wk (a.wk 0))
    ((Judges.here (Γ:=Γ) (a:=a)).wk (a.wk 0)) .here))
  simp only [Nat.max_self] at k
  exact k

theorem applyProp (h : Judges Γ p (prop a)) (hu : Judges Γ u a) (hv : Judges Γ v a) :
    Judges Γ (evaluate p u v) (.two .ident u v) := by
  have m := h.app hu
  rw [Expr.subst, Expr.sub_wk] at m
  have t := m.app hv
  change Judges Γ _ (Expr.subst 0 v (.two .ident (u.wk 0) (.var 0))) at t
  rw [Expr.subst, Expr.sub_wk] at t
  exact t

theorem pairTypeTyped (ha : Judges Γ a (.univ i)) : Judges Γ (pairType a) (.univ i) := by
  have t := Judges.sigma ha (ha.wk a)
  rw [Nat.max_self] at t
  exact t

theorem pairTyped (ha : Judges Γ a (.univ i)) (hu : Judges Γ u a) (hv : Judges Γ v a) :
    Judges Γ (.pack (pairType a) u v) (pairType a) := by
  refine .pack (pairTypeTyped ha) hu ?_
  rw [Expr.sub_wk]; exact hv

theorem doubleBeta (y p t : Expr) :
    Conv (.two .app (double y p) t) (pairType (.two .app p t)) := by
  apply Conv.trans .beta
  rw [← sub_replace, pairType, sub, sub_wk, sub_replace, Display.evalBeta]
  exact .refl _

section
variable (hy : Judges Γ y (.univ i)) (hp : Judges Γ p (y.fn (.univ j)))
include hy hp

theorem pointwiseTyped : Judges Γ (pointwise y p) (.univ (max i j)) :=
  .pi hy (propTyped (Display.evalTyped hp))

theorem doubleTyped : Judges Γ (double y p) (y.fn (.univ j)) :=
  .lam hy (pairTypeTyped (Display.evalTyped hp))

theorem spaceTyped : Judges Γ (space y p) (.univ (max i j)) :=
  Display.totalTyped hy (doubleTyped hy hp)

theorem indexTyped : Judges Γ (index y p) ((space y p).fn y) :=
  Display.fstTyped hy (doubleTyped hy hp)

theorem sectionsTyped : Judges Γ (sections y p) (.univ (max i j)) := by
  have t := Display.sectionsTyped (spaceTyped hy hp) hp (indexTyped hy hp)
  rw [Nat.max_eq_left (Nat.le_max_right i j)] at t; exact t

theorem components (hz : Judges Γ z (space y p)) :
    Judges Γ (.one .snd z) (pairType (.two .app p (.two .app (index y p) z))) := by
  have k := hp.applyFn ((indexTyped hy hp).applyFn hz)
  have e : Conv (.one .fst z) (.two .app (index y p) z) :=
    .symm (Conv.beta (a:=space y p) (x:=.one .fst (.var 0)) (y:=z))
  exact (Display.secondTyped hz).conv (pairTypeTyped k)
    (.trans (.two (.refl _) e) (doubleBeta _ _ _))

theorem firstTyped : Judges Γ (first y p) (sections y p) := by
  let w := space y p
  have t := Judges.here (Γ:=Γ) (a:=space y p)
  rw [wk_space] at t
  unfold sections Display.sections Display.sectionBody Display.eval
  rw [wk_index]
  exact .lam (spaceTyped hy hp) (.fst (components (hy.wk w) (hp.wkFn w) t))

theorem secondTyped : Judges Γ (second y p) (sections y p) := by
  let w := space y p
  have t := Judges.here (Γ:=Γ) (a:=space y p)
  rw [wk_space] at t
  have v := Judges.snd (components (hy.wk w) (hp.wkFn w) t)
  rw [Expr.sub_wk] at v
  unfold sections Display.sections Display.sectionBody Display.eval
  rw [wk_index]
  exact .lam (spaceTyped hy hp) v

theorem tripleTyped (ht : Judges Γ t y) (hu : Judges Γ u (.two .app p t))
    (hv : Judges Γ v (.two .app p t)) :
    Judges Γ (triple y p t u v) (space y p) := by
  have h := pairTyped (hp.applyFn ht) hu hv
  have k := doubleTyped hy hp
  exact Display.pairTyped hy k ht (h.conv (k.applyFn ht) (doubleBeta _ _ _).symm)

end
end RSTT.FlatParameters.Test
