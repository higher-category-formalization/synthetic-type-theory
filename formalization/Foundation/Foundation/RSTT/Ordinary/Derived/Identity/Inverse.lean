import Foundation.RSTT.Ordinary.Derived.Identity.BasedCriterion

/-!
# Equivalences from a pair of inverse paths

For f : A → D, g : D → A and y : D, the map from the fiber of f ∘ g
to the fiber of f sends (z,p) to (g z,p). A homotopy g ∘ f ~ id makes
this surjective up to paths. Hence the contraction of the former fiber
descends, without a triangle equation on the supplied paths.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l}
  {A D E : Ty S n m} {P : Ty S n (m+1)}
  {x y u v p f : Tm S n m}

variable {g k z : Tm S n m}

def Witness.moveEquiv (t : IsType B Γ A) (u : IsType B Γ D)
    (r : Path B Γ (A.arrow D) f g) (e : Witness B Γ (A.isEquiv D f)) :
    Witness B Γ (A.isEquiv D g) := by
  let h := t.arr u
  have k := h.newest
  rw [Ty.arrow_sub] at k
  let w := k.isEquiv (u.wk h)
  have p := w.transport r.typed (d := e.term) (by
    rw [Ty.isEquiv_sub, Ty.drop_inst, Ty.drop_inst]
    exact e.typed)
  rw [Ty.isEquiv_sub, Ty.drop_inst, Ty.drop_inst] at p
  exact p.witness

def identityEquiv (t : IsType B Γ A) : Witness B Γ (A.isEquiv A .identity) :=
  let v := t.newest
  (JudgmentalIso.ofBodies v v (.refl v) (.refl v)).isEquiv

def Witness.atArgument (e : Path B Γ (A.arrow D) f g) (a : HasType B Γ x A) :
    Path B Γ D (f.app x) (g.app x) := by
  let h := e.typed.regular.out.openPath.1
  have u := h.newest
  rw [Ty.arrow_sub] at u
  have r := e.onBody (D := D) (d := .app (.var 0) (x.sub TSub.shift))
    (u.applyArrow (a.wk h))
  simp only [Tm.sub, Tm.drop_inst] at r
  exact r

def Derivation.idAt (a : HasType B Γ x A) : TmEq B Γ (Tm.identity.app x) x A := by
  have h := Derivation.piBeta a.regular.out a.regular.out.newest a
  rw [Ty.drop_inst] at h
  exact h

structure Inverse (B : Base T n) (Γ : Ctx S n m) (A D : Ty S n m)
    (f g : Tm S n m) where
  forward : HasType B Γ f (A.arrow D)
  backward : HasType B Γ g (D.arrow A)
  left : Path B Γ (A.arrow A) (.compose g f) .identity
  right : Path B Γ (D.arrow D) (.compose f g) .identity

namespace Inverse
variable (d : Inverse B Γ A D f g)
include d

def flip : Inverse B Γ D A g f := ⟨d.backward, d.forward, d.right, d.left⟩

def wk (t : IsType B Γ E) :
    Inverse B (Γ.snoc E) (A.sub TSub.shift) (D.sub TSub.shift) (f.sub TSub.shift) (g.sub TSub.shift) :=
  ⟨d.forward.wkArrow t, d.backward.wkArrow t, by
    have r := d.left.wk t
    rw [Ty.sub, Ty.arrow_sub, Tm.compose_sub] at r
    exact r, by
    have r := d.right.wk t
    rw [Ty.sub, Ty.arrow_sub, Tm.compose_sub] at r
    exact r⟩

def leftAt (a : HasType B Γ x A) : Path B Γ A (g.app (f.app x)) x :=
  (d.left.atArgument a).changeEnds (d.forward.composeAt d.backward a) a.idAt

def composite (b : HasType B Γ y D) : Contr B Γ (D.fiber D (.compose f g) y) :=
  let t := b.regular.out
  (Witness.moveEquiv t t d.right.reverse (identityEquiv t)).atFiber b

def send (g z : Tm S n m) := Tm.pair (g.app z.fst) z.snd

def sendTyped (b : HasType B Γ y D) (r : HasType B Γ z (D.fiber D (.compose f g) y)) :
    HasType B Γ (send g z) (A.fiber D f y) := by
  have e := Derivation.snd r
  rw [Ty.fiberField_inst] at e
  exact d.forward.fiberPair (d.backward.applyArrow (.fst r))
    (.conv e (.pathEq (.tyRefl b.regular.out) (d.backward.composeAt d.forward (.fst r)) (.refl b)))

def sendPair (b : HasType B Γ y D) (a : HasType B Γ x D)
    (e : HasType B Γ p (.path D (f.app (g.app x)) y)) :
    TmEq B Γ (send g (.pair x p)) (.pair (g.app x) p) (A.fiber D f y) := by
  let t := d.backward.composeArrow d.forward
  let h := (t.fiber b).openSigma.2
  have k : HasType B Γ p ((D.fiberField (.compose f g) y).sub (TSub.one x)) := by
    rw [Ty.fiberField_inst]
    exact .conv e (.pathEq (.tyRefl b.regular.out) (d.backward.composeAt d.forward a).sym (.refl b))
  let r := Derivation.fstBeta a.regular.out h a k
  have i := Derivation.sndBetaOf h a k
  rw [Ty.fiberField_inst] at i
  let v := d.backward.arrowCongr r
  let q := (d.forward.fiber b).openSigma.2
  refine q.pairCongr v (.eqConv i ?_)
  rw [Ty.fiberField_inst]
  exact .pathEq (.tyRefl b.regular.out)
    ((d.backward.composeAt d.forward a).trans (d.forward.arrowCongr v.sym)) (.refl b)

def compare (b : HasType B Γ y D) (u : HasType B Γ z (D.fiber D (.compose f g) y))
    (v : HasType B Γ k (A.fiber D f y)) : Path B Γ (A.fiber D f y) (send g z) k := by
  let h := (d.forward.fiber b).openSigma.2
  let a := Derivation.fst v
  let q := (d.leftAt a).reverse
  have r := h.transport q.typed (.snd v)
  let w := Total.pairPath h q.typed (.snd v)
  rw [Ty.fiberField_inst] at r
  let x := d.forward.applyArrow a
  let t := (d.backward.composeArrow d.forward).fiberPair x
    (.conv r (.pathEq (.tyRefl b.regular.out) (d.backward.composeAt d.forward x).sym (.refl b)))
  let m := d.composite b
  let L := u.regular.out
  have l := L.newest
  rw [Ty.fiber_sub, Tm.compose_sub] at l
  have j := (m.join u t).onBody (D := A.fiber D f y)
    (d := send (g.sub TSub.shift) (.var 0)) (by
      rw [Ty.fiber_sub]
      exact (d.wk L).sendTyped (b.wk L) l)
  simp only [send, Tm.sub, Tm.drop_inst] at j
  exact (j.changeEnds (.refl (d.sendTyped b u)) (d.sendPair b x r)).concat
    (w.reverse.concat (Derivation.sigmaEta v).sym.toPath)

def fiber (b : HasType B Γ y D) : Contr B Γ (A.fiber D f y) := by
  let z := (d.composite b).center
  let h := d.forward.fiber b
  have k := h.newest
  have r := z.wk h
  rw [Ty.fiber_sub] at k
  rw [Judgment.sub, Ty.fiber_sub, Tm.compose_sub] at r
  refine contract (d.sendTyped b z) ?_
  rw [Ty.fiber_sub]
  simp only [send, Tm.sub]
  exact (d.wk h).compare (b.wk h) r k

def equiv : Witness B Γ (A.isEquiv D f) :=
  let t := d.backward.regular.out.openPi.1
  ((d.wk t).fiber t.newest).lam

end Inverse
end RSTT.Ordinary
