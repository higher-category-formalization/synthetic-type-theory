import Foundation.Semantics.Descent.Equations
import Foundation.Semantics.Descent.Functor

/-!
# Descent for arbitrary ordinary derivations

The syntax in this experiment is exactly Foundation's current system C.
No branch of the simultaneous induction requires a realization, an
evaluator of the syntax quotient, or a filter on admissible derivations.
-/
namespace RSTT.Descent
open Ordinary Semantics Classifying
universe o h t s
variable {S : Signature} {T : Language S} {M : CwF.{o,h,t,s}}
  {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {A C P : Ty S n m}
  {a b c : Tm S n m}

namespace Coordinates
variable {D : Coordinates T M}

namespace Equations
variable (L : D.Equations)
include L

theorem jEq {P P' : Ty S n (m+2)} {A' : Ty S n m} {a' d d' : Tm S n m}
    (u : TyEq B Γ (Ty.jType A a P) (Ty.jType A' a' P'))
    (e : TyEq B Γ A A') (v : TmEq B Γ a a' A)
    (r : TyEq B Γ (Ty.atPath P a (.refl a)) (Ty.atPath P' a' (.refl a')))
    (t : TmEq B Γ d d' (Ty.atPath P a (.refl a)))
    (h : D.Deep B Γ (Ty.jType A a P) (Ty.jType A' a' P'))
    (i : D.Deep B Γ A A') (s : D.TermEq B Γ a a' A)
    (m : D.Deep B Γ (Ty.atPath P a (.refl a)) (Ty.atPath P' a' (.refl a')))
    (k : D.TermEq B Γ d d' (Ty.atPath P a (.refl a))) :
    D.TermEq B Γ (.j (Ty.jType A a P) d) (.j (Ty.jType A' a' P') d') (Ty.jType A a P) := by
  intro w x y
  have j := L.j u e v r t h.motiveEq i.top s m.top k w
  exact Eq.trans (L.tmRaw (a := sectionAt w x)
    (b := sectionAt w (.idElim u.regular.out.1 v.regular.out.2.1 t.regular.out.2.1)) rfl rfl) (j.trans (L.convert (y := sectionAt w y) rfl (.tySym u) (h.top _ _ _).symm))

def Valid (D : Coordinates T M) (B : Base T n) (Γ : Ctx S n m) : Judgment S n m → Prop
  | .ctx | .ty _ | .tm _ _ => True
  | .te P Q => D.Deep B Γ P Q
  | .eq x y E => D.TermEq B Γ x y E

set_option maxHeartbeats 1200000 in
theorem all {z : Judgment S n m} (d : Derivation B Γ z) : Valid D B Γ z := by
  induction d with
  | nil | snoc | unitF | symbolF | pathF | piF | sigmaF | extF | var | unit | idElim | introId
  | lam | app | pair | fst | snd | conv | abort | glue | extIntro | evalAt => trivial
  | tyRefl => exact L.toBasic.deepRefl
  | tySym e h => exact L.toBasic.deepSym e h
  | tyTrans e f h i => exact L.toBasic.deepTrans e f h i
  | symbolEq a _ _ e f _ _ h =>
    obtain ⟨v⟩ := L.signature
    simpa only [Valid, Deep] using L.toCoherent.symbol v a e f h
  | pathEq u e f h i j => simpa only [Valid, Deep] using L.path u e f (Deep.top h) i j
  | piEq _ u v _ h i =>
    simp only [Valid, Deep]
    exact ⟨L.pi u v (Deep.top h) (Deep.top i), i⟩
  | sigmaEq _ u v _ h i => simpa only [Valid, Deep] using L.sigma u v (Deep.top h) (Deep.top i)
  | extEq u w e f _ h i => simpa only [Valid, Deep] using L.ext u w e f (Deep.top h) i
  | refl => exact fun _ _ _ => L.tmRaw rfl rfl
  | sym _ h => exact fun w x y => (h w y x).symm
  | trans e _ h i => exact fun w x y => (h w x e.regular.out.2.2).trans (i w _ y)
  | eqConv _ t h i => exact L.toCoherent.change t (Deep.top i) h
  | jBeta t x d _ _ _ => exact L.jBeta t x d
  | jEq u e v r t h i s m k => exact L.jEq u e v r t h i s m k
  | reflEq e h => exact L.toCoherent.reflEq e h
  | lamEq t e _ h => exact L.lam t e h
  | appEq e f _ h i _ => exact L.toCoherent.appEq e f h i
  | pairEq p q e f _ _ _ h i _ => exact L.toCoherent.pairEq p q e f h i
  | fstEq e h => exact L.toCoherent.fstEq e h
  | sndEq e _ h _ => exact L.toCoherent.sndEq e h
  | piBeta t x y _ _ _ => exact L.piBeta t x y
  | piEta t _ => exact L.piEta t
  | fstBeta p q x y _ _ _ _ => exact L.fstBeta p q x y
  | sndBeta p q x y u _ _ _ _ h => exact L.sndBeta p q x y u (Deep.top h)
  | sigmaEta t _ => exact L.sigmaEta t
  | abortEq h _ _ => exact L.toCovers.abortEq h
  | betaL t u c x y e _ _ _ h => exact L.toCovers.release t (L.branches u c x y e h).1
  | betaR t u c x y e _ _ _ h => exact L.toCovers.release t (L.branches u c x y e h).2
  | eta u x _ => exact L.toCovers.eta u x
  | glueEq u t x y e f _ i j k l => exact L.toCovers.glueEq u t x y e f i j k l
  | boundary f t h _ => exact L.boundary f t h
  | extBeta j w c a b r t u _ _ _ _ h => exact L.extBeta j w c a b r t u h
  | extEta t _ => exact L.extEta t
  | extLamEq j w c a e r _ _ _ h i => exact L.extLam j w c a e r h i
  | evalEq e t p h => exact L.toCoherent.evalEq e t p h
  | point s t e d _ => exact L.toCoherent.points (.whole s t e) d
  | pointOn s t p q e d _ => exact L.toCoherent.points (.onShape s t p q e) d
  | star a tail e _ h =>
    exact L.toCoherent.subst (tail.fit (.one a.regular.ctx a) e.regular.ctx) e h

theorem types (e : TyEq B Γ A C) : D.TypeEq B Γ A C := Deep.top (L.all e)
theorem terms (e : TmEq B Γ a b A) : D.TermEq B Γ a b A := L.all e

theorem laws : D.Laws where
  toBasic := L.toBasic
  tyEq := fun {X x y} e => L.types e X.wf x.ok y.ok
  tmEq := by
    intro X x y e
    have h := L.terms e.eq X.wf x.ok e.eq.regular.out.2.2
    exact h.trans (L.convert (y := y) rfl e.ty (L.types e.ty _ _ _))

/-- In particular, any term can be read through a classifier in the
target without additional assumptions on the derivation. -/
theorem realization {X : Context T} (x : Value X) :
    (Classifying.interpret (L.laws.functor.classifier (X := X)
      (Quotient.mk _ x.code)) x.ok).val = D.val x :=
  L.laws.recover x

end Equations

end Coordinates
end RSTT.Descent
