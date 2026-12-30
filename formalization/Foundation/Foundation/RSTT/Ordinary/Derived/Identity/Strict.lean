import Foundation.RSTT.Ordinary.Derived.Identity.Criterion

/-!
# Comparing strict and homotopy fibers

The canonical map takes b : P(y) to (r(y,b),refl y) in fib(f,y).
Construct a section of its fibers by J, varying y and the path from
f(x) to y. Computation on the image gives the normalization required
by FiberSection.equivalence.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat} {B : Base T n}
  {Γ : Ctx S n m} {Δ : Ctx S n l} {σ : TSub S n m l}
  {L A D : Ty S n m} {P : Ty S n (m+1)}
  {f i r x y a b p z : Tm S n m}

namespace Projection

def inclusion (r y : Tm S n m) : Tm S n m :=
  .lam (embed (r.sub TSub.shift) (y.sub TSub.shift) (.var 0))

theorem inclusion_sub (r y : Tm S n m) (σ : TSub S n m l) :
    (inclusion r y).sub σ = inclusion (r.sub σ) (y.sub σ) := by
  rw [inclusion, Tm.sub, embed_sub, Tm.shift_sub, Tm.shift_sub]
  rfl

/-- Fiber of the canonical inclusion at a point z of fib(f,y). -/
def comparison (L A : Ty S n m) (P : Ty S n (m+1)) (f r y z : Tm S n m) : Ty S n m :=
  (P.sub (TSub.one y)).fiber (L.fiber A f y) (inclusion r y) z

theorem comparison_sub (L A : Ty S n m) (P : Ty S n (m+1)) (f r y z : Tm S n m)
    (σ : TSub S n m l) :
    (comparison L A P f r y z).sub σ = comparison (L.sub σ) (A.sub σ)
      (P.sub (TSub.lift σ)) (f.sub σ) (r.sub σ) (y.sub σ) (z.sub σ) := by
  rw [comparison, Ty.fiber_sub, Ty.inst_sub, Ty.fiber_sub, inclusion_sub]
  rfl

def motive (L A : Ty S n m) (P : Ty S n (m+1)) (f r x : Tm S n m) : Ty S n (m+2) :=
  comparison (L.sub TSub.dropTwo) (A.sub TSub.dropTwo) (P.sub (TSub.lift TSub.dropTwo))
    (f.sub TSub.dropTwo) (r.sub TSub.dropTwo) (.var 1) (.pair (x.sub TSub.dropTwo) (.var 0))

private theorem twoLift (σ : TSub S n m l) :
    TSub.comp TSub.dropTwo (TSub.lift (TSub.lift σ)) = TSub.comp σ TSub.dropTwo := by
  rw [TSub.dropTwo, TSub.assoc, TSub.shift_lift, ← TSub.assoc, TSub.shift_lift, TSub.assoc]
  rfl

theorem motive_sub (L A : Ty S n m) (P : Ty S n (m+1)) (f r x : Tm S n m)
    (σ : TSub S n m l) :
    (motive L A P f r x).sub (TSub.lift (TSub.lift σ)) =
    motive (L.sub σ) (A.sub σ) (P.sub (TSub.lift σ)) (f.sub σ) (r.sub σ) (x.sub σ) := by
  simp only [motive, comparison_sub, Ty.sub_comp, Tm.sub_comp, TSub.lift_comp,
    twoLift, Tm.sub]
  rfl

theorem motive_at (L A : Ty S n m) (P : Ty S n (m+1)) (f r x y p : Tm S n m) :
    (motive L A P f r x).atPath y p = comparison L A P f r y (.pair x p) := by
  have t : TSub.comp TSub.dropTwo (TSub.two y p) = Tm.var := rfl
  rw [Ty.atPath_two, motive, comparison_sub, Ty.drop_two, Ty.drop_two,
    Tm.drop_two, Tm.drop_two, Tm.sub, Tm.sub, Tm.drop_two,
    Ty.sub_comp _ (TSub.lift TSub.dropTwo), TSub.lift_comp, t, TSub.lift_id, Ty.sub_id]
  rfl

def initial (f i x : Tm S n m) : Tm S n m :=
  .pair (i.app x).snd (.refl (.pair x (.refl (f.app x))))

def inductionMap (L A : Ty S n m) (P : Ty S n (m+1)) (f i r x : Tm S n m) : Tm S n m :=
  .j (A.jType (f.app x) (motive L A P f r x)) (initial f i x)

theorem inductionMap_sub (L A : Ty S n m) (P : Ty S n (m+1)) (f i r x : Tm S n m)
    (σ : TSub S n m l) :
    (inductionMap L A P f i r x).sub σ = inductionMap (L.sub σ) (A.sub σ)
      (P.sub (TSub.lift σ)) (f.sub σ) (i.sub σ) (r.sub σ) (x.sub σ) := by
  simp only [inductionMap, initial, Tm.sub, Ty.jType_sub, motive_sub]

def choose (L A : Ty S n m) (P : Ty S n (m+1)) (f i r y z : Tm S n m) : Tm S n m :=
  .app (.app (inductionMap L A P f i r z.fst) y) z.snd

theorem choose_sub (L A : Ty S n m) (P : Ty S n (m+1)) (f i r y z : Tm S n m)
    (σ : TSub S n m l) :
    (choose L A P f i r y z).sub σ = choose (L.sub σ) (A.sub σ)
      (P.sub (TSub.lift σ)) (f.sub σ) (i.sub σ) (r.sub σ) (y.sub σ) (z.sub σ) := by
  simp only [choose, Tm.sub, inductionMap_sub]

variable (u : Projection B Γ L A P f i r)
include u

def inclusionTyped (t : HasType B Γ y A) :
    HasType B Γ (inclusion r y) ((P.sub (TSub.one y)).arrow (L.fiber A f y)) :=
  .lam (u.family.instantiate t.regular.ctx t) (u.embedBody t)

def inclusionBeta (t : HasType B Γ y A) (v : HasType B Γ b (P.sub (TSub.one y))) :
    TmEq B Γ (.app (inclusion r y) b) (embed r y b) (L.fiber A f y) := by
  have h := Derivation.piBeta v.regular.out (u.embedBody t) v
  rw [Ty.drop_inst, embed_sub, Tm.drop_inst, Tm.drop_inst] at h
  exact h

def motiveForm (v : HasType B Γ x L) :
    IsType B ((Γ.snoc A).snoc (A.fromPoint (f.app x))) (motive L A P f r x) := by
  let q := (u.map.applyArrow v).genericPath
  let w := q.regular.ctx
  let t : TypedSubst B Γ _ TSub.dropTwo :=
    (TypedSubst.shift w.openCtx.1).comp (.shift w)
  let g := u.subst t
  exact (g.inclusionTyped q.regular.out.openPath.2.2).fiber (g.map.fiberPair (v.replace t) q)

def initialEq (v : HasType B Γ x L) :
    TmEq B Γ (.app (inclusion r (f.app x)) (i.app x).snd)
      (.pair x (.refl (f.app x))) (L.fiber A f (f.app x)) := by
  let a := u.over v
  let t := u.map.applyArrow v
  let e := (u.family.pairCongr a (.refl (u.field v))).trans
    (Derivation.sigmaEta (u.iso.forward.applyArrow v)).sym
  let b := (u.iso.backward.arrowCongr e).trans (u.iso.forward.cancelAt u.iso.backward u.iso.left v)
  refine (u.inclusionBeta t (u.field v)).trans ((u.map.fiber t).openSigma.2.pairCongr b ?_)
  rw [Ty.fiberField_inst]
  exact .refl (.conv (.introId t)
    (.pathEq (.tyRefl u.base) (u.atCode t (u.field v)).sym (.refl t)))

def initialTyped (v : HasType B Γ x L) :
    HasType B Γ (initial f i x) ((motive L A P f r x).atPath (f.app x) (.refl (f.app x))) := by
  let t := u.map.applyArrow v
  let e := u.initialEq v
  rw [motive_at]
  exact (u.inclusionTyped t).fiberPair (u.field v) (.conv (.introId e.regular.out.2.2)
    (.pathEq (.tyRefl e.regular.out.1) e.sym (.refl e.regular.out.2.2)))

def inductionTyped (v : HasType B Γ x L) :
    HasType B Γ (inductionMap L A P f i r x) (A.jType (f.app x) (motive L A P f r x)) :=
  let t := u.map.applyArrow v
  .idElim (t.jType (u.motiveForm v)) t (u.initialTyped v)

def choice (t : HasType B Γ y A) (d : HasType B Γ z (L.fiber A f y)) :
    HasType B Γ (choose L A P f i r y z) (comparison L A P f r y z) := by
  have h := Derivation.snd d
  rw [Ty.fiberField_inst] at h
  have k := (u.inductionTyped (.fst d)).applyJ t h
  rw [motive_at] at k
  let l := u.map.fiber t
  let w := ((u.inclusionTyped t).wkArrow l).fiber l.newest
  have e := w.fiberEq (.sym (.sigmaEta d))
  change TyEq _ _ (((P.sub (TSub.one y)).fibers (L.fiber A f y) (inclusion r y)).sub _)
    (((P.sub (TSub.one y)).fibers (L.fiber A f y) (inclusion r y)).sub _) at e
  rw [Ty.fibers_inst, Ty.fibers_inst] at e
  exact .conv k e

def inductionCongr {x' : Tm S n m} (e : TmEq B Γ x x' L) :
    TmEq B Γ (inductionMap L A P f i r x) (inductionMap L A P f i r x')
      (A.jType (f.app x) (motive L A P f r x)) := by
  let t := u.domain
  let g := (u.subst (.shift t.extend)).inductionTyped t.newest
  have k := g.termCongr (.single t.regular.ctx e)
  have a : TSub.comp (TSub.shift (S := S) (n := n)) (TSub.one x) = Tm.var := rfl
  have b : TSub.comp (TSub.shift (S := S) (n := n)) (TSub.one x') = Tm.var := rfl
  simp only [inductionMap_sub, Ty.jType_sub, motive_sub, Tm.sub, Ty.drop_inst, Tm.drop_inst,
    Ty.sub_comp P, TSub.lift_comp, a, b, TSub.lift_id, Ty.sub_id] at k
  exact k


/-- Change both endpoint and reflexivity proof in the motive of J. -/
def changeEndpoint (t : HasType B Γ y A) (v : HasType B Γ b (P.sub (TSub.one y))) :
    TyEq B Γ ((motive L A P f r (r.app (.pair y b))).atPath
      (f.app (r.app (.pair y b))) (.refl (f.app (r.app (.pair y b)))))
      (comparison L A P f r y (.app (inclusion r y) b)) := by
  let d := u.code t v
  let a := u.map.applyArrow d
  let q := u.atCode t v
  have e := (Related.single t.regular.ctx q).snoc a.fromPoint
    (x := .refl (f.app (r.app (.pair y b)))) (y := .refl y)
    (by rw [Ty.fromPoint_inst]; exact .reflEq q)
  have k := (u.motiveForm d).typeCongr e
  change TyEq _ _ ((motive L A P f r _).sub (TSub.two _ _))
    ((motive L A P f r _).sub (TSub.two _ _)) at k
  rw [← Ty.atPath_two, ← Ty.atPath_two, motive_at _ _ _ _ _ _ y] at k
  let l := u.map.fiber t
  let w := ((u.inclusionTyped t).wkArrow l).fiber l.newest
  have s := w.fiberEq (u.inclusionBeta t v).sym
  change TyEq _ _ (((P.sub (TSub.one y)).fibers (L.fiber A f y) (inclusion r y)).sub _)
    (((P.sub (TSub.one y)).fibers (L.fiber A f y) (inclusion r y)).sub _) at s
  rw [Ty.fibers_inst, Ty.fibers_inst] at s
  exact .tyTrans k s

def choiceComputes (t : HasType B Γ y A) (v : HasType B Γ b (P.sub (TSub.one y))) :
    TmEq B Γ (choose L A P f i r y (.app (inclusion r y) b)) (initial f i (r.app (.pair y b)))
      (comparison L A P f r y (.app (inclusion r y) b)) := by
  let d := u.code t v
  let q := u.atCode t v
  let a := u.map.applyArrow d
  let j := (u.map.fiber t).openSigma.2
  have p : HasType B Γ (.refl y) ((A.fiberField f y).sub (TSub.one (r.app (.pair y b)))) := by
    rw [Ty.fiberField_inst]
    exact .conv (.introId t) (.pathEq (.tyRefl u.base) q.sym (.refl t))
  let e := (u.inclusionBeta t v).sym
  let e₀ := (Derivation.fstBeta u.domain j d p).sym.trans (.fstEq e)
  have e₁ := (j.sndBetaOf d p).sym.trans ((Derivation.sndCongr e).eqConv
    (j.fiberEq (.fstBeta u.domain j d p)))
  rw [Ty.fiberField_inst] at e₁
  let h := (Derivation.reflEq q).eqConv (.pathEq (.tyRefl u.base) (.refl a) q)
  have g := (u.inductionCongr e₀).appCongr q
  change TmEq _ _ _ _ ((Ty.pi (A.fromPoint (f.app (r.app (.pair y b))))
    (motive L A P f r (r.app (.pair y b)))).sub (TSub.one (f.app (r.app (.pair y b))))) at g
  rw [Ty.sub, Ty.fromPoint_inst] at g
  let k := g.appCongr ((h.trans e₁).eqConv (.pathEq (.tyRefl u.base) (.refl a) q.sym))
  exact (k.sym.trans (.inductPathBeta (u.motiveForm d) a (u.initialTyped d))).eqConv
    (u.changeEndpoint t v)


def choiceBeta (t : HasType B Γ y A) (v : HasType B Γ b (P.sub (TSub.one y))) :
    TmEq B Γ (choose L A P f i r y (.app (inclusion r y) b)) (.pair b (.refl (.app (inclusion r y) b)))
      (comparison L A P f r y (.app (inclusion r y) b)) := by
  let d := u.code t v
  let q := u.atCode t v
  let a := u.map.applyArrow d
  let k := u.inclusionTyped t
  let l := u.map.fiber t
  let j := (k.fiber (k.applyArrow v)).openSigma.2
  let s := u.split t v
  let e := ((Derivation.sndCongr s).eqConv (u.family.fiberEq
    ((Derivation.fstEq s).trans (.fstBeta u.base u.family t v)))).trans (u.family.sndBetaOf t v)
  refine (u.choiceComputes t v).trans (j.pairCongr e ?_)
  rw [Ty.fiberField_inst]
  let h := (Derivation.reflEq q).eqConv (.pathEq (.tyRefl u.base) (.refl a) q)
  let w := (l.openSigma.2.pairCongr (.refl d) (by rw [Ty.fiberField_inst]; exact h)).trans
    (u.inclusionBeta t v).sym
  exact (Derivation.reflEq w).eqConv
    (.pathEq (.tyRefl l) (w.trans (k.arrowCongr e).sym) w)

omit u in
def sectionBody (L A : Ty S n m) (P : Ty S n (m+1)) (f i r y : Tm S n m) : Tm S n (m+1) :=
  choose (L.sub TSub.shift) (A.sub TSub.shift) (P.sub (TSub.lift TSub.shift))
    (f.sub TSub.shift) (i.sub TSub.shift) (r.sub TSub.shift) (y.sub TSub.shift) (.var 0)

def inclusionSection (t : HasType B Γ y A) :
    FiberSection B Γ (P.sub (TSub.one y)) (L.fiber A f y) (inclusion r y)
      (sectionBody L A P f i r y) := by
  let h := u.map.fiber t
  have g := h.newest
  rw [Ty.fiber_sub] at g
  refine ⟨u.inclusionTyped t, ?_⟩
  rw [Ty.fibers, Ty.inst_sub, Ty.fiber_sub, inclusion_sub]
  exact (u.subst (.shift h.extend)).choice (t.wk h) g

/-- The comparison from the displayed fiber to the homotopy fiber is
an equivalence, without any contractibility or extensionality assumption. -/
def strictEquiv (t : HasType B Γ y A) :
    Witness B Γ ((P.sub (TSub.one y)).isEquiv (L.fiber A f y) (inclusion r y)) := by
  let h := u.family.instantiate t.regular.ctx t
  have g := h.newest
  rw [Ty.inst_sub] at g
  let e := (u.subst (.shift h.extend)).choiceBeta (t.wk h) g
  refine (u.inclusionSection t).equivalence ?_
  rw [Ty.atImage, Ty.fiberLine, sectionBody, Tm.sub_comp, TSub.lift_one_arg, choose_sub,
    Ty.sub_comp L, Ty.sub_comp A, Ty.sub_comp P (TSub.lift TSub.shift),
    TSub.lift_comp, Tm.sub_comp f,
    Tm.sub_comp i, Tm.sub_comp r, Tm.sub_comp y, TSub.shift_snoc, Tm.expand,
    inclusion_sub, Ty.inst_sub, Ty.fiber_sub]
  exact e.toPath

end Projection
end RSTT.Ordinary
