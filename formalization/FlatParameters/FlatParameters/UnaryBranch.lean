import FlatParameters.UnaryComparison

/-! For any flat cube in V, one whole face suffices. The result
is a truncated sum of lifts with paths. There is no choice of a
preferred face at the intersection. -/
namespace RSTT.FlatParameters.Probes
open TT LICS.Mode Transpose Derivation.Disjunction Derivation.GluingHorn
set_option maxRecDepth 22000
set_option maxHeartbeats 3300000
variable {Γ : Env} {x y a f g q p r : Expr}

def disjoin (p r : Expr) := Expr.one .trunc (.two .sum p r)

theorem disjoinProp (hp : Judges Γ p (.univ 0)) (hr : Judges Γ r (.univ 0)) :
    Judges Γ (evaluate propEither p r) (Test.prop (disjoin p r)) := by
  have h := (propEitherTyped Γ).app hp
  change Judges Γ _ (.bind .pi (.univ 0) (Test.prop (disjoin (p.wk 0) (.var 0)))) at h
  have k := h.app hr
  rw [← sub_replace,Test.sub_prop,disjoin,sub,sub,sub_replace,Expr.sub_wk] at k
  exact k

theorem disjoinIntro (hp : Judges Γ p (.univ 0)) (hr : Judges Γ r (.univ 0)) :
    Judges Γ (evaluate (introOp 0) p r)
      (.bind .sigma (p.fn (disjoin p r)) ((r.fn (disjoin p r)).wk 0)) := by
  let d := fun x y => Expr.bind .sigma (Expr.fn x (disjoin x y)) ((Expr.fn y (disjoin x y)).wk 0)
  have sub_d (s : Sub) (x y : Expr) : sub s (d x y) = d (sub s x) (sub s y) := by
    simp only [d,disjoin,sub,sub_fn,sub_wk]
  have t : Judges Γ (introOp 0) (.bind .pi (.univ 0) (.bind .pi (.univ 0)
      (d (.var 1) (.var 0)))) := introTyped Γ 0
  have h := t.app hp
  rw [← sub_replace,sub,sub_d] at h
  change Judges Γ _ (.bind .pi (.univ 0) (d (p.wk 0) (.var 0))) at h
  have k := h.app hr
  rw [← sub_replace,sub_d,sub_replace,Expr.sub_wk] at k
  exact k

def branch (x y f g q : Expr) := disjoin (fiber x f q) (fiber y g q)
def branches (x y a f g : Expr) := Expr.bind .lam a
  (branch (x.wk 0) (y.wk 0) (f.wk 0) (g.wk 0) (.var 0))

theorem beta (x y a f g q : Expr) :
    Conv (.two .app (branches x y a f g) q) (branch x y f g q) := by
  apply Conv.trans .beta
  rw [← sub_replace,branch,disjoin,sub,sub,sub_fiber,sub_fiber]
  simp only [sub_replace,Expr.sub_wk]; exact .refl _

theorem wk_branches (x y a f g : Expr) :
    (branches x y a f g).wk 0 = branches (x.wk 0) (y.wk 0) (a.wk 0) (f.wk 0) (g.wk 0) := by
  rw [wk_subst (branches _ _ _ _ _)]
  simp only [branches,branch,disjoin,sub,sub_fiber,sub_wk]
  simp only [← wk_subst]; rfl

section
variable (hx : Judges Γ x (.univ 0)) (hy : Judges Γ y (.univ 0)) (ha : Judges Γ a (.univ 0))
    (hf : Judges Γ f (x.fn a)) (hg : Judges Γ g (y.fn a))
include hx hy ha hf hg

theorem branchTyped (hq : Judges Γ q a) : Judges Γ (branch x y f g q) (.univ 0) :=
  .trunc (.sum (fiberTyped hx ha hf hq) (fiberTyped hy ha hg hq))

theorem branchesTyped : Judges Γ (branches x y a f g) (a.fn (.univ 0)) :=
  .lam ha (branchTyped (hx.wk a) (hy.wk a) (ha.wk a) (hf.wkFn a) (hg.wkFn a) .here)

theorem branchProp : ∃ c, Judges Γ c (Test.pointwise a (branches x y a f g)) := by
  have t := branchesTyped hx hy ha hf hg
  have c := disjoinProp (fiberTyped (hx.wk a) (ha.wk a) (hf.wkFn a) .here)
    (fiberTyped (hy.wk a) (ha.wk a) (hg.wkFn a) .here)
  have d := Test.propTyped ((t.wkFn a).applyFn .here)
  unfold Test.pointwise Display.eval
  rw [wk_branches] at d ⊢
  exact ⟨_, .lam ha (c.conv d (Test.propCongr (beta _ _ _ _ _ _).symm))⟩

theorem branchLeft : ∃ l, Judges Γ l (Display.sections x (branches x y a f g) f) := by
  have t := branchesTyped hx hy ha hf hg
  have h := (hf.wkFn x).applyFn .here
  have i := disjoinIntro (fiberTyped (hx.wk x) (ha.wk x) (hf.wkFn x) h)
    (fiberTyped (hy.wk x) (ha.wk x) (hg.wkFn x) h)
  have u := (Judges.fst i).applyFn (pairFiber (hx.wk x) (ha.wk x) (hf.wkFn x) h .here (.refl h))
  have d := (t.wkFn x).applyFn h
  unfold Display.sections Display.sectionBody
  rw [wk_branches] at d ⊢
  exact ⟨_, .lam hx (u.conv d (beta _ _ _ _ _ _).symm)⟩

theorem branchRight : ∃ r, Judges Γ r (Display.sections y (branches x y a f g) g) := by
  have t := branchesTyped hx hy ha hf hg
  have h := (hg.wkFn y).applyFn .here
  have i := disjoinIntro (fiberTyped (hx.wk y) (ha.wk y) (hf.wkFn y) h)
    (fiberTyped (hy.wk y) (ha.wk y) (hg.wkFn y) h)
  have s := Judges.snd i
  rw [Expr.sub_wk] at s
  have u := s.applyFn (pairFiber (hy.wk y) (ha.wk y) (hg.wkFn y) h .here (.refl h))
  have d := (t.wkFn y).applyFn h
  unfold Display.sections Display.sectionBody
  rw [wk_branches] at d ⊢
  exact ⟨_, .lam hy (u.conv d (beta _ _ _ _ _ _).symm)⟩

end

theorem singleFace
    (hx : Judges (Γ.lock flat) x (.univ 0)) (hy : Judges (Γ.lock flat) y (.univ 0))
    (ha : Judges (Γ.lock flat) a (.univ 0)) (hf : Judges (Γ.lock flat) f (x.fn a))
    (hg : Judges (Γ.lock flat) g (y.fn a))
    (h : Joint Γ x y a f g) (hq : Judges (Γ.lock flat) q a) :
    ∃ t, Judges (Γ.lock flat) t (branch x y f g q) := by
  obtain ⟨c,hc⟩ := branchProp hx hy ha hf hg
  obtain ⟨l,hl⟩ := branchLeft hx hy ha hf hg
  obtain ⟨r,hr⟩ := branchRight hx hy ha hf hg
  obtain ⟨u,hu⟩ := h (branchesTyped hx hy ha hf hg) hc hl hr
  have z := hu.app hq
  rw [Expr.subst,Expr.sub_wk] at z
  exact ⟨_, z.conv (branchTyped hx hy ha hf hg hq) (beta _ _ _ _ _ _)⟩

namespace Comparison
def uniform (n : Nat) (q : Expr) := branch (cubes n X) (cubes n Y) (act n X jL) (act n Y jR) q

theorem uniformFace (n : Nat) (hq : Judges (Γ.lock flat) q (cubes n V)) :
    ∃ t, Judges (Γ.lock flat) t (uniform n q) :=
  singleFace (cubesTyped n (XTyped _)) (cubesTyped n (YTyped _)) (cubesTyped n (VTyped _))
    (actTyped n (XTyped _) (jLTyped _)) (actTyped n (YTyped _) (jRTyped _))
    (compareCubes Γ n) hq
end Comparison
end RSTT.FlatParameters.Probes
