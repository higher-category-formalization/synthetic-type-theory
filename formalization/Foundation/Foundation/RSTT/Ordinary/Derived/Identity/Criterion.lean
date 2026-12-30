import Foundation.RSTT.Ordinary.Derived.Identity.Projection

/-!
# Fiber criterion for a display map

In one direction the strict fiber is a judgmental retract of the
homotopy fiber. In the other a normalized section of the homotopy
fibers suffices by J. Neither direction uses function extensionality.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat} {B : Base T n}
  {Γ : Ctx S n m} {Δ : Ctx S n l} {σ : TSub S n m l}
  {L A D : Ty S n m} {P : Ty S n (m+1)}
  {f i r x y a b p z : Tm S n m}

namespace Projection

theorem decode_sub (A : Ty S n m) (P : Ty S n (m+1)) (f i y z : Tm S n m)
    (σ : TSub S n m l) :
    (decode A P f i y z).sub σ = decode (A.sub σ) (P.sub (TSub.lift σ))
      (f.sub σ) (i.sub σ) (y.sub σ) (z.sub σ) := by
  simp only [decode, Tm.transport_sub, Tm.sub]

theorem embed_sub (r y b : Tm S n m) (σ : TSub S n m l) :
    (embed r y b).sub σ = embed (r.sub σ) (y.sub σ) (b.sub σ) := by
  simp only [embed, Tm.sub]

variable (u : Projection B Γ L A P f i r)
include u

def beta (t : HasType B Γ y A) (v : HasType B Γ b (P.sub (TSub.one y))) :
    TmEq B Γ (decode A P f i y (embed r y b)) b (P.sub (TSub.one y)) := by
  let d := u.code t v
  let w := u.intro t v
  let j := (u.map.fiber t).openSigma.2
  have a : HasType B Γ (.refl y) ((A.fiberField f y).sub (TSub.one (r.app (.pair y b)))) := by
    rw [Ty.fiberField_inst]
    exact .conv (.introId t) (.pathEq (.tyRefl u.base) (u.atCode t v).sym (.refl t))
  let e := Derivation.fstBeta u.domain j d a
  let h := (u.iso.forward.arrowCongr e).trans (u.split t v)
  let m := u.over (Derivation.fst w)
  let l := (Derivation.fstEq h).trans (.fstBeta u.base u.family t v)
  let q := m.trans l
  let b₁ := (Derivation.sndCongr h).eqConv (u.family.fiberEq m.sym)
  let b₂ := (u.family.sndBetaOf t v).eqConv (u.family.fiberEq q.sym)
  have p := (j.sndBetaOf d a).eqConv (j.fiberEq e.sym)
  rw [Ty.fiberField_inst] at p
  exact (u.family.transportCongr q t p (b₁.trans b₂)).trans (u.family.transportBeta t v)

def embedBody (t : HasType B Γ y A) :
    HasType B (Γ.snoc (P.sub (TSub.one y)))
      (embed (r.sub TSub.shift) (y.sub TSub.shift) (.var 0))
      ((L.fiber A f y).sub TSub.shift) := by
  let h := u.family.instantiate t.regular.ctx t
  have g := h.newest
  rw [Ty.inst_sub] at g
  rw [Ty.fiber_sub]
  exact (u.subst (.shift h.extend)).intro (t.wk h) g

def decodeBody (t : HasType B Γ y A) :
    HasType B (Γ.snoc (L.fiber A f y))
      (decode (A.sub TSub.shift) (P.sub (TSub.lift TSub.shift))
        (f.sub TSub.shift) (i.sub TSub.shift) (y.sub TSub.shift) (.var 0))
      ((P.sub (TSub.one y)).sub TSub.shift) := by
  let h := u.map.fiber t
  have g := h.newest
  rw [Ty.fiber_sub] at g
  rw [Ty.inst_sub]
  exact (u.subst (.shift h.extend)).elim g

def retract (t : HasType B Γ y A) :
    JudgmentalRetract B Γ (P.sub (TSub.one y)) (L.fiber A f y)
      (.lam (embed (r.sub TSub.shift) (y.sub TSub.shift) (.var 0)))
      (.lam (decode (A.sub TSub.shift) (P.sub (TSub.lift TSub.shift))
        (f.sub TSub.shift) (i.sub TSub.shift) (y.sub TSub.shift) (.var 0))) := by
  let h := u.family.instantiate t.regular.ctx t
  have g := h.newest
  rw [Ty.inst_sub] at g
  refine .ofBodies (u.embedBody t) (u.decodeBody t) ?_
  rw [decode_sub, Ty.sub_comp _ TSub.shift, Ty.sub_comp _ (TSub.lift TSub.shift),
    TSub.lift_comp, TSub.shift_snoc, Tm.sub_comp, Tm.sub_comp, Tm.sub_comp, Ty.inst_sub]
  exact (u.subst (.shift h.extend)).beta (t.wk h) g

def contractAt (eqv : Witness B Γ (L.isEquiv A f)) (t : HasType B Γ y A) :
    Contr B Γ (P.sub (TSub.one y)) :=
  (u.retract t).contract (eqv.atFiber t)

def embedPath {b' : Tm S n m} (t : HasType B Γ y A)
    (d : Path B Γ (P.sub (TSub.one y)) b b') :
    Path B Γ (L.fiber A f y) (embed r y b) (embed r y b') := by
  let T := u.family.instantiate t.regular.ctx t
  let a := u.embedBody t
  let e := d.typed.regular.out.openPath.2
  have l := Derivation.piBeta T a e.1
  have k := Derivation.piBeta T a e.2
  rw [Ty.drop_inst, embed_sub, Tm.drop_inst, Tm.drop_inst] at l k
  exact (d.ap (.lam T a)).changeEnds l k

def imageLine (t : HasType B Γ x L) (c : Contr B Γ (P.sub (TSub.one (f.app x)))) :
    Path B Γ (L.fiber A f (f.app x)) (embed r (f.app x) c.term.fst)
      (.pair x (.refl (f.app x))) := by
  let y := u.map.applyArrow t
  let k := u.iso.forward.applyArrow t
  let a := u.over t
  let e := (u.family.pairCongr a (.refl (u.field t))).trans (Derivation.sigmaEta k).sym
  let b := (u.iso.backward.arrowCongr e).trans (u.iso.forward.cancelAt u.iso.backward u.iso.left t)
  let r := (u.map.fiber y).openSigma.2
  let p := u.embedPath y (c.line (u.field t))
  refine p.concat (r.pairCongr b ?_).toPath
  rw [Ty.fiberField_inst]
  exact .refl (.conv (.introId y)
    (.pathEq (.tyRefl u.base) (u.atCode y (u.field t)).sym (.refl y)))

/-- A fiberwise contraction yields a homotopy inverse by the normalized
section criterion. The coherence at the image is exactly imageLine. -/
def equivalence (c : Contr B (Γ.snoc A) P) : Witness B Γ (L.isEquiv A f) := by
  let a := u.base
  let b := u.domain
  have e := c.center
  have w := (u.subst (.shift a.extend))
  have v := w.intro a.newest (b := c.term.fst) (by rw [Ty.reopen]; exact e)
  let s := FiberSection.mk u.map v
  let t := TypedSubst.shift b.extend
  have d : HasType B (Γ.snoc L) (c.term.sub (TSub.snoc TSub.shift f.expand))
      (((P.sub (TSub.lift TSub.shift)).sub (TSub.one f.expand)).isContr) := by
    rw [Ty.sub_comp, TSub.lift_one_arg, ← Ty.isContr_sub]
    exact c.typed.replace (t.snoc (A := A) u.map.expand)
  let l := (u.subst t).imageLine b.newest d.witness
  refine s.equivalence ?_
  change Witness _ _ (.atImage L A f (embed (r.sub TSub.shift) (.var 0) c.term.fst))
  rw [Ty.atImage, Ty.fiberLine, Tm.sub_comp, TSub.lift_one_arg, embed_sub,
    Tm.sub_comp, TSub.shift_snoc]
  exact l

/-- Characterization in the opposite direction at a fresh base variable. -/
def fibers (e : Witness B Γ (L.isEquiv A f)) : Contr B (Γ.snoc A) P := by
  let t := u.base
  have q := e.wk t
  rw [Ty.isEquiv_sub] at q
  have w := (u.subst (.shift t.extend)).contractAt q t.newest
  rw [Ty.reopen] at w
  exact w

end Projection
end RSTT.Ordinary
