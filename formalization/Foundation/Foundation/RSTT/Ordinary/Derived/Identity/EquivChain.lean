import Foundation.RSTT.Ordinary.Derived.Identity.ComposeFiber

/-!
# Equivalences compose

Over z choose a center (y,q) for the second fiber and a center
(x,p) for the first fiber at y. Contract the outer and inner
choices in turn to compute the resulting section at an image.
-/
namespace RSTT.Ordinary
variable {S : Signature} {T : Language S} {n m l : Nat} {B : Base T n}
  {Γ : Ctx S n m} {Θ : Ctx S n l} {A D E : Ty S n m} {σ : TSub S n m l}
  {f g a b x y z u v p q : Tm S n m}

namespace ComposeFiber
variable {α β : Tm S n m}

def pick (α y : Tm S n m) := (α.app y).fst

def stage (D E : Ty S n m) (f g α y z q : Tm S n m) :=
  both D E f g y z (pick α y) q

def liftSecond (D E : Ty S n m) (f g α z v : Tm S n m) :=
  stage D E f g α v.fst z v.snd

def composite (D E : Ty S n m) (f g α β z : Tm S n m) :=
  liftSecond D E f g α z (pick β z)

theorem stage_sub :
    (stage D E f g α y z q).sub σ = stage (D.sub σ) (E.sub σ) (f.sub σ) (g.sub σ)
      (α.sub σ) (y.sub σ) (z.sub σ) (q.sub σ) := by
  rw [stage, both_sub]; rfl

theorem lift_sub :
    (liftSecond D E f g α z v).sub σ = liftSecond (D.sub σ) (E.sub σ) (f.sub σ)
      (g.sub σ) (α.sub σ) (z.sub σ) (v.sub σ) := by
  rw [liftSecond, stage_sub]; rfl

theorem composite_sub :
    (composite D E f g α β z).sub σ = composite (D.sub σ) (E.sub σ) (f.sub σ)
      (g.sub σ) (α.sub σ) (β.sub σ) (z.sub σ) := by
  rw [composite, lift_sub]; rfl

def body (D E : Ty S n m) (f g α β : Tm S n m) :=
  composite (D.sub TSub.shift) (E.sub TSub.shift) (f.sub TSub.shift) (g.sub TSub.shift)
    (α.sub TSub.shift) (β.sub TSub.shift) (.var 0)

theorem body_inst :
    (body D E f g α β).sub (TSub.one z) = composite D E f g α β z := by
  rw [body, composite_sub, Ty.drop_inst, Ty.drop_inst, Tm.drop_inst, Tm.drop_inst,
    Tm.drop_inst, Tm.drop_inst]
  rfl

theorem body_sub :
    (body D E f g α β).sub σ.lift = body (D.sub σ) (E.sub σ) (f.sub σ)
      (g.sub σ) (α.sub σ) (β.sub σ) := by
  simp only [body, composite_sub, Tm.shift_sub, Ty.shift_sub]
  rfl

def choice (a : HasType B Γ α (A.isEquiv D f)) (Y : HasType B Γ y D) :
    HasType B Γ (pick α y) (A.fiber D f y) :=
  (a.witness.atFiber Y).center

variable (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (D.arrow E))
  (U : HasType B Γ α (A.isEquiv D f)) (V : HasType B Γ β (D.isEquiv E g))
include F G U

def step (Y : HasType B Γ y D) (Q : HasType B Γ q (.path E (g.app y) z)) :
    HasType B Γ (stage D E f g α y z q) (A.fiber E (.compose g f) z) :=
  paired F G (choice U Y) Q

def liftTerm (R : HasType B Γ v (D.fiber E g z)) :
    HasType B Γ (liftSecond D E f g α z v) (A.fiber E (.compose g f) z) := by
  have q := Derivation.snd R
  rw [Ty.fiberField_inst] at q
  exact step F G U (.fst R) q

def liftBeta (Y : HasType B Γ y D) (Q : HasType B Γ q (.path E (g.app y) z)) :
    TmEq B Γ (liftSecond D E f g α z (.pair y q)) (stage D E f g α y z q)
      (A.fiber E (.compose g f) z) := by
  let L := G.fiber Q.regular.out.openPath.2.2
  let t := fields L
  have l := F.replace t.1
  have r := G.replace t.1
  have e := U.replace t.1
  simp only [Judgment.sub, Ty.isEquiv_sub] at e
  simp only [Judgment.sub, Ty.arrow_sub] at l r
  have a := step l r e t.2.1 t.2.2
  rw [← Tm.compose_sub, ← Ty.fiber_sub] at a
  have b := fieldsBeta L Y Q a
  have h : TSub.comp (TSub.dropTwo : TSub S n m (m+2)) TSub.split = TSub.shift := rfl
  simp only [Tm.sigmaElim, stage_sub, Tm.drop_two, Ty.drop_two,
    Tm.sub_comp _ TSub.dropTwo TSub.split, Ty.sub_comp _ TSub.dropTwo TSub.split,
    h, Tm.drop_inst, Ty.drop_inst] at b
  exact b

def inner (X : HasType B Γ x A) :
    let y := f.app x
    let z := g.app y
    Path B Γ (A.fiber E (.compose g f) z) (stage D E f g α y z (.refl z)) (.pair x (.refl z)) := by
  let Y := F.applyArrow X
  let Z := G.applyArrow Y
  let c := U.witness.atFiber Y
  let l := c.line (F.fiberPair X (.introId Y))
  let L := F.fiber Y
  have t := L.newest
  rw [Ty.fiber_sub] at t
  have e := paired (F.wkArrow L) (G.wkArrow L) t (.introId ((G.wkArrow L).applyArrow (Y.wk L)))
  rw [← Tm.compose_sub] at e
  have h : HasType B (Γ.snoc (A.fiber D f (f.app x))) (both (D.sub TSub.shift) (E.sub TSub.shift)
      (f.sub TSub.shift) (g.sub TSub.shift) ((f.app x).sub TSub.shift) ((g.app (f.app x)).sub TSub.shift)
      (.var 0) (.refl ((g.app (f.app x)).sub TSub.shift)))
      ((A.fiber E (.compose g f) (g.app (f.app x))).sub TSub.shift) := by
    rw [Ty.fiber_sub]; exact e
  have k := l.onBody h
  simp only [both_sub, Ty.drop_inst, Tm.drop_inst, Tm.sub] at k
  exact k.concat ((pairBeta F G X (.introId Y) (.introId Z)).trans (rawBeta F G X)).toPath

include V

def outer (X : HasType B Γ x A) :
    let z := g.app (f.app x)
    Path B Γ (A.fiber E (.compose g f) z) (composite D E f g α β z) (.pair x (.refl z)) := by
  let Y := F.applyArrow X
  let Z := G.applyArrow Y
  let L := G.fiber Z
  let l := (V.witness.atFiber Z).line (G.fiberPair Y (.introId Z))
  have t := L.newest
  have a := U.wk L
  simp only [Judgment.sub, Ty.isEquiv_sub] at a
  rw [Ty.fiber_sub] at t
  have e := liftTerm (F.wkArrow L) (G.wkArrow L) a t
  rw [← Tm.compose_sub, ← Ty.fiber_sub] at e
  have k := l.onBody e
  simp only [lift_sub, Ty.drop_inst, Tm.drop_inst] at k
  exact k.concat ((liftBeta F G U Y (.introId Z)).toPath.concat (inner F G U X))

def candidate : FiberSection B Γ A E (.compose g f) (body D E f g α β) := by
  let h := V.regular.out.openPi.1
  have a := U.wk h
  have b := V.wk h
  simp only [Judgment.sub, Ty.isEquiv_sub] at a b
  refine ⟨F.composeArrow G, ?_⟩
  rw [Ty.fibers, Tm.compose_sub]
  exact liftTerm (F.wkArrow h) (G.wkArrow h) a (choice b h.newest)

def atComposite (X : HasType B Γ x A) :
    let r := Tm.compose g f
    Witness B Γ (A.fiberLine E r (body D E f g α β) x (r.app x) (.refl (r.app x))) := by
  let s := candidate F G U V
  let t := F.composeAt G X
  let w := X.regular.ctx
  let p := Related.single w t
  have e := s.sectionTerm.termCongr p
  have T := s.sectionTerm.regular.out.typeCongr p
  rw [Ty.fibers_inst, body_inst, body_inst] at e
  rw [Ty.fibers_inst, Ty.fibers_inst] at T
  let h := (outer F G U V X).convert (.pathEq (.tySym T)
    (.refl (outer F G U V X).typed.regular.out.openPath.2.1)
    (.refl (outer F G U V X).typed.regular.out.openPath.2.2))
  let d := s.map.applyArrow X
  let k := (s.map.fiber d).openSigma.2
  have a : TmEq B Γ (.pair x (.refl ((Tm.compose g f).app x)))
      (.pair x (.refl (g.app (f.app x)))) (A.fiber E (.compose g f) ((Tm.compose g f).app x)) := by
    refine k.pairCongr (.refl X) ?_
    rw [Ty.fiberField_inst]
    exact .reflEq t
  dsimp only [Ty.fiberLine]
  rw [body_inst]
  exact h.changeEnds e.sym a.sym

def composeEquiv : Witness B Γ (A.isEquiv E (.compose g f)) := by
  let L := F.regular.out.openPi.1
  have u := U.wk L
  have v := V.wk L
  simp only [Judgment.sub, Ty.isEquiv_sub] at u v
  refine (candidate F G U V).equivalence ?_
  simp only [Ty.atImage, body_sub, Tm.expand, Tm.compose_sub]
  exact atComposite (F.wkArrow L) (G.wkArrow L) u v L.newest

end ComposeFiber
end RSTT.Ordinary
