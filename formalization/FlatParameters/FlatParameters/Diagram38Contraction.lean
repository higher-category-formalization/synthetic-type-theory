import FlatParameters.Diagram38InverseLaws

/-! Apply extensionality to the contraction of X and the relative
contraction of X × I. The other two composites compute by beta and eta. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Interval
open TT
open RelativeGluing (Product productTyped)
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
variable {Γ : Env} {y f g a j : Expr}

theorem linePoint (y f z : Expr) :
    Conv (.two .app (twice (project y) (evaluate y) f) z) (.two .app f (retract z)) :=
  .trans (preAt _ _ _ _ _ _) (.trans (evaluateBeta _ _ _)
    (.two (.refl _) (.pack (.refl _) (.refl _) .beta)))

theorem pointPoint (y f a : Expr) :
    Conv (.two .app (twice (constant y) (atCenter y) f) a) (.two .app f center) := by
  refine .trans (.two (constantBeta y _) (.refl a)) (.trans .beta ?_)
  rw [Expr.sub_wk]
  exact centerBeta _ _

theorem lineBack (y g : Expr) :
    Conv (twice (evaluate y) (project y) g) (.bind .lam I (.two .app (g.wk 0) (.var 0))) := by
  refine .trans (preBeta _ _ _ _ _) (.bind (.refl _) ?_)
  simp only [wk_subst,sub,sub_project]
  exact .trans (.two (.refl _) (inclusionBeta _)) (projectBeta _ _ _ _)

theorem pointBack (y a : Expr) : Conv (twice (atCenter y) (constant y) a) a := by
  refine .trans (centerBeta _ _) (.trans (.two (constantBeta _ _) (.refl _)) (.trans .beta ?_))
  rw [Expr.sub_wk]
  exact .refl _

def path (x y k f t : Expr) :=
  Ext.apply 1 x (.bind .lam x (y.wk 0)) k f (.bind .lam x (.two .ap (f.wk 0) t))

theorem pathTyped {x k z t : Expr} (hx : Judges Γ x (.univ 1)) (hy : Judges Γ y (.univ 1))
    (hk : Judges Γ k (x.fn y)) (hf : Judges Γ f (x.fn y))
    (hz : Judges (Γ.bind x) z (x.wk 0))
    (ht : Judges (Γ.bind x) t (.two .ident z (.var 0)))
    (hb : Conv (.two .app (k.wk 0) (.var 0)) (.two .app (f.wk 0) z)) :
    Judges Γ (path x y k f t) (.two .ident k f) := by
  have h := hf.wkFn x
  have u := Judges.ident (hy.wk x) ((hk.wkFn x).applyFn .here) (h.applyFn .here)
  exact Ext.bodyTyped hx (hy.wk x) hk hf (.lam hx ((h.ap hz .here ht).conv u
    (.two hb.symm (.refl _))))

def linePath (y f : Expr) :=
  path (Product X) y (twice (project y) (evaluate y) f) f (.two .app cylinderPath (.var 0))
def pointPath (y f : Expr) :=
  path X y (twice (constant y) (atCenter y) f) f (.two .app walk (.var 0))

variable (hy : Judges Γ y (.univ 1))
include hy

theorem linePathTyped (hf : Judges Γ f ((Product X).fn y)) :
    Judges Γ (linePath y f) (roundTrip (project y) (evaluate y) f) := by
  have s := productTyped (xTyped Γ)
  have u : Judges (Γ.bind (Product X)) (.var 0) (Product X) := .here
  have v : Judges (Γ.bind (Product X)) (retract (.var 0)) (Product X) :=
    .pack (productTyped (xTyped _)) (centerTyped _) u.snd
  refine pathTyped s hy ((projectTyped hy).applyFn ((evaluateTyped hy).applyFn hf)) hf
    v (retractAt u) ?_
  simp only [wk_subst,twice,sub,sub_project,sub_evaluate]
  exact linePoint _ _ _

theorem pointPathTyped (hf : Judges Γ f (X.fn y)) :
    Judges Γ (pointPath y f) (roundTrip (constant y) (atCenter y) f) := by
  have u : Judges (Γ.bind X) (.var 0) X := .here
  refine pathTyped (xTyped Γ) hy ((constantTyped hy).applyFn ((atCenterTyped hy).applyFn hf))
    hf (centerTyped _) (walkAt u) ?_
  simp only [wk_subst,twice,sub,sub_constant,sub_atCenter]
  exact pointPoint _ _ _

theorem lineEta (hg : Judges Γ g (I.fn y)) :
    Judges Γ (.one .eta g) (roundTrip (evaluate y) (project y) g) :=
  (Judges.piEta hg).conv (roundTripTyped ((Judges.basic .interval).fn hy)
    (evaluateTyped hy) (projectTyped hy) hg) (.two (lineBack y g).symm (.refl _))

theorem pointRefl (ha : Judges Γ a y) :
    Judges Γ (.one .refl a) (roundTrip (atCenter y) (constant y) a) :=
  (Judges.refl ha).conv (roundTripTyped hy (atCenterTyped hy) (constantTyped hy) ha)
    (.two (pointBack y a).symm (.refl _))

end RSTT.FlatParameters.Derivation.Diagram38.Interval
