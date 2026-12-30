import Foundation.RSTT.Ordinary.Derived.Identity.Internal

/-!
# Display maps and strict fibers

A map f : L → A presented by a judgmental isomorphism L ≅ Σ a, P(a)
over A. This includes first projection and restriction along an inclusion.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat} {B : Base T n}
  {Γ : Ctx S n m} {Δ : Ctx S n l} {σ : TSub S n m l}
  {L A D : Ty S n m} {P : Ty S n (m+1)}
  {f i r x y a b p z : Tm S n m}

theorem Tm.compose_sub (r i : Tm S n m) (σ : TSub S n m l) :
    (r.compose i).sub σ = (r.sub σ).compose (i.sub σ) := by
  simp only [Tm.compose, Tm.sub, Tm.shift_sub]
  rfl

def JudgmentalIso.subst (u : JudgmentalIso B Γ L D i r) (h : TypedSubst B Γ Δ σ) :
    JudgmentalIso B Δ (L.sub σ) (D.sub σ) (i.sub σ) (r.sub σ) where
  forward := by rw [← Ty.arrow_sub]; exact u.forward.replace h
  backward := by rw [← Ty.arrow_sub]; exact u.backward.replace h
  left := by rw [← Ty.arrow_sub, ← Tm.compose_sub]; exact u.left.replace h
  right := by rw [← Ty.arrow_sub, ← Tm.compose_sub]; exact u.right.replace h

def Derivation.cancelAt (u : HasType B Γ i (L.arrow D)) (v : HasType B Γ r (D.arrow L))
    (e : TmEq B Γ (.compose r i) .identity (L.arrow L)) (a : HasType B Γ x L) :
    TmEq B Γ (.app r (.app i x)) x L := by
  let t := a.regular.out
  let b := (v.wkArrow t).applyArrow u.expand
  have d := (b.expandLam.sym.trans (e.expandEq.trans t.newest.expandLam)).replaceEq
    (.one a.regular.ctx a)
  simp only [Tm.sub, Tm.drop_inst, Tm.expand_inst, Ty.drop_inst] at d
  exact d

/-- Congruence for transport, allowing the starting point to change. -/
def Derivation.transportCongr {a' p' b' : Tm S n m}
    (h : IsType B (Γ.snoc A) P) (q : TmEq B Γ a a' A)
    (t : HasType B Γ y A) (e : TmEq B Γ p p' (.path A a y))
    (d : TmEq B Γ b b' (P.sub (TSub.one a))) :
    TmEq B Γ (.transport A P a y p b) (.transport A P a' y p' b') (P.sub (TSub.one y)) := by
  let u := t.regular.out
  let v := q.regular.out.2.1
  let E := Derivation.pathEq (.tyRefl (u.wk u)) (q.wk u) (.refl u.newest)
  let W := (Derivation.tyRefl u).piCongr (E.piCongr (.tyRefl (h.wk v.fromPoint)))
  let k := Derivation.jEq (C := P.sub TSub.shift) (C' := P.sub TSub.shift)
    W (.tyRefl u) q (by rw [Ty.atPath_drop, Ty.atPath_drop]; exact h.fiberEq q)
    (by rw [Ty.atPath_drop]; exact d)
  have g := k.appCongr (.refl t)
  change TmEq _ _ _ _ ((Ty.pi (A.fromPoint a) (P.sub TSub.shift)).sub (TSub.one y)) at g
  rw [Ty.sub, Ty.fromPoint_inst, Ty.shift_sub] at g
  have s := g.appCongr e
  rw [Ty.drop_inst] at s
  exact s

structure Projection (B : Base T n) (Γ : Ctx S n m) (L A : Ty S n m) (P : Ty S n (m+1))
    (f i r : Tm S n m) where
  iso : JudgmentalIso B Γ L (.sigma A P) i r
  map : HasType B Γ f (L.arrow A)
  square : TmEq B (Γ.snoc L) f.expand i.expand.fst (A.sub TSub.shift)

namespace Projection

variable (u : Projection B Γ L A P f i r)
include u

def domain : IsType B Γ L := u.map.regular.out.openPi.1

def family : IsType B (Γ.snoc A) P := u.iso.backward.regular.out.openPi.1.openSigma.2

def base : IsType B Γ A := u.family.regular.ctx.openCtx.2

def subst (h : TypedSubst B Γ Δ σ) :
    Projection B Δ (L.sub σ) (A.sub σ) (P.sub (TSub.lift σ)) (f.sub σ) (i.sub σ) (r.sub σ) := by
  let t := u.domain.replace h
  refine ⟨u.iso.subst h, ?_, ?_⟩
  · rw [← Ty.arrow_sub]; exact u.map.replace h
  · have e := u.square.replaceEq (h.lift t.extend (.tyRefl t))
    simp only [Tm.sub, Tm.expand_sub, Ty.shift_sub] at e
    exact e

def over (t : HasType B Γ x L) : TmEq B Γ (f.app x) (i.app x).fst A := by
  have e := u.square.replaceEq (.one t.regular.ctx t)
  simp only [Tm.expand_inst, Tm.sub, Ty.drop_inst] at e
  exact e

def code (t : HasType B Γ y A) (v : HasType B Γ b (P.sub (TSub.one y))) :
    HasType B Γ (r.app (.pair y b)) L :=
  u.iso.backward.applyArrow (.pair u.base u.family t v)

def split (t : HasType B Γ y A) (v : HasType B Γ b (P.sub (TSub.one y))) :
    TmEq B Γ (i.app (r.app (.pair y b))) (.pair y b) (.sigma A P) :=
  u.iso.backward.cancelAt u.iso.forward u.iso.right (.pair u.base u.family t v)

def atCode (t : HasType B Γ y A) (v : HasType B Γ b (P.sub (TSub.one y))) :
    TmEq B Γ (f.app (r.app (.pair y b))) y A :=
  (u.over (u.code t v)).trans ((Derivation.fstEq (u.split t v)).trans (.fstBeta u.base u.family t v))

omit u in
def embed (r y b : Tm S n m) : Tm S n m := .pair (r.app (.pair y b)) (.refl y)

def intro (t : HasType B Γ y A) (v : HasType B Γ b (P.sub (TSub.one y))) :
    HasType B Γ (embed r y b) (L.fiber A f y) :=
  u.map.fiberPair (u.code t v)
    (.conv (.introId t) (.pathEq (.tyRefl u.base) (u.atCode t v).sym (.refl t)))

def field (v : HasType B Γ x L) : HasType B Γ (i.app x).snd (P.sub (TSub.one (f.app x))) :=
  .conv (.snd (u.iso.forward.applyArrow v)) (u.family.fiberEq (u.over v).sym)

omit u in
def decode (A : Ty S n m) (P : Ty S n (m+1)) (f i y z : Tm S n m) : Tm S n m :=
  .transport A P (f.app z.fst) y z.snd (i.app z.fst).snd

def elim (t : HasType B Γ z (L.fiber A f y)) :
    HasType B Γ (decode A P f i y z) (P.sub (TSub.one y)) := by
  have e := Derivation.snd t
  rw [Ty.fiberField_inst] at e
  exact u.family.transport e (u.field (.fst t))

end Projection
end RSTT.Ordinary
