import SimplicialSound.Retract

/-!
# Two independent carriers and a function parameter

Read the ordinary function and diagram in the same ambient context.
The function can vary over the ambient parameters, even when the
carrier objects are fixed. Its specialization to a global map is the
usual postcomposition on powers.
-/
namespace RSTT.Simplicial.Families.Sound
open Ordinary Transfer Transfer.Double Segal Segal.Split

universe u v w r
variable {n m i j : Nat} {B : Base theory n} {Γ : Ctx sig n m}
  {I J : Cube sig} {K : Shape I} {L : Shape J}
  {A : Ty sig n m} {h f : Tm sig n m} {t : Tm sig (n+1) m}
  {p q : Point sig n} {k : Split.Side}
  {W : Double.{w}} {V : Double.{v}} {X : Double.{u}} {Y : Double.{r}}

open Diagrams

namespace Post

variable {C : Shape I} {D : Ty sig n m} {g : Tm sig n m}

def raw (K : Shape I) (g f : Tm sig n m) : Tm sig n m :=
  .extLam K (.app (g.ps .weaken) f.openSection)

theorem raw_ps (K : Shape I) (g f : Tm sig n m) (σ : PSub sig n j) :
    (raw K g f).ps σ = raw K (g.ps σ) (f.ps σ) := by
  simp only [raw,Tm.openSection,Tm.ps,Tm.weak_lift]
  rfl

theorem raw_sub (K : Shape I) (g f : Tm sig n m) (σ : TSub sig n m j) :
    (raw K g f).sub σ = raw K (g.sub σ) (f.sub σ) := by
  simp only [raw,Tm.openSection,Tm.sub,Tm.mixed]

def under (K : Shape I) (u : HasType B Γ g (A.arrow D)) :
    HasType (B.over K) (Γ.ps .weaken) (g.ps .weaken) ((A.ps .weaken).arrow (D.ps .weaken)) := by
  have a := u.rebase (.enter u.regular.ctx.wf K)
  simp only [Judgment.ps,Ty.arrow,Ty.ps,Ty.mixed] at a
  exact a

def typed (u : HasType B Γ g (A.arrow D))
    (v : HasType B Γ f (.ext C K (A.ps .weaken) t)) :
    HasType B Γ (raw K g f) (.ext C K (D.ps .weaken) (.app (g.ps .weaken) t)) := by
  let d := v.regular.out.openExt
  let y := (under K u).applyArrow v.openSection
  exact Derivation.extIntro d.inclusion d.ctx y.regular.out
    ((under C u).applyArrow d.boundary) y ((under C u).arrowCongr (v.openBoundary d.ctx.wf))

def apply (u : Hom W (Double.power X Y)) (a : Hom W X) : Hom W Y :=
  (uncurry u).comp (pair (.id _) a)

def map {P : Double} (u : Hom W (Double.power X Y))
    (v : Hom W (Double.power P X)) : Hom W (Double.power P Y) :=
  curry (apply (u.comp (fst W P)) (uncurry v))

variable {P Q : Double} {l : Hom Q P} {b : Hom W (Double.power Q X)}

theorem natural (u : Hom W (Double.power X Y)) (v : Hom W (Double.power P X)) (e : Hom V W) :
    map (u.comp e) (v.comp e) = (map u v).comp e := by
  apply uncurry_inj
  rw [uncurry_pre e (map u v),map,map,uncurry_curry,uncurry_curry]
  rfl

theorem restrict_map (u : Hom W (Double.power X Y))
    (v : Hom W (Double.power P X)) (l : Hom Q P) :
    (restrict l Y).comp (map u v) = map u ((restrict l X).comp v) := by
  rw [map,← curry_restrict]
  rfl

theorem fixed (r : Hom X Y) (v : Hom W (Double.power P X)) :
    map (curry (r.comp (snd W X))) v = (postAt P r).comp v := by
  rw [map,apply,uncurry_pre,uncurry_curry]
  change curry (r.comp (uncurry v)) = _
  rw [curry_post,curry_uncurry]

def fill (u : Hom W (Double.power X Y)) (v : Fill l b) :
    Fill l (map u b) :=
  asFill ⟨map u v.map, (restrict_map u v.map l).trans (congrArg (map u) (asLift v).lies)⟩

theorem fill_pull (u : Hom W (Double.power X Y)) (v : Fill l b) (e : Hom V W) :
    (fill (u.comp e) (Diagrams.pull v e)).map = (Diagrams.pull (fill u v) e).map :=
  natural u v.map e

theorem eval (u : Hom W (Double.power X Y)) (v : Fill l b) (z : Hom W P) :
    (Extension.eval (fill u v) z).map = apply u (Extension.eval v z).map := by
  change (uncurry (map u v.map)).comp _ = _
  rw [map,uncurry_curry]
  rfl

theorem endpoint (u : Hom W (Double.power X Y)) (v : Fill l b) (z : Hom W Q) :
    (Extension.eval (fill u v) (l.comp z)).map = apply u ((uncurry b).comp (pair (.id _) z)) := by
  rw [eval,Extension.eval_boundary]
  rfl

/-- The two-carrier operation commutes with the interpreted 5.21
inclusion. On the right the prescribed diagram is itself acted on. -/
theorem up_map {b : Boundary k W X} (u : Hom W (Double.power X Y)) (v : small k b) :
    (fill u (up v)).map = (up (k := k) (b := map u b) (fill u v)).map := by
  change map u (up v).map = _
  rw [Sound.up_map]
  exact (restrict_map u v.map _).symm.trans (Sound.up_map (k := k) (b := map u b) (fill u v)).symm

theorem down_map {b : Boundary k W X} (u : Hom W (Double.power X Y)) (v : big k b) :
    (fill u (down v)).map = (restrict (diagonal k) Y).comp (fill u v).map := by
  change map u (down v).map = _
  rw [Sound.down_map]
  exact (restrict_map u v.map _).symm

end Post

end RSTT.Simplicial.Families.Sound
