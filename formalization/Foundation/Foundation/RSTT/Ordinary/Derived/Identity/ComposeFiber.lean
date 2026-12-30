import Foundation.RSTT.Ordinary.Derived.Identity.Truncation
import Foundation.RSTT.Ordinary.Derived.Identity.Concatenation

/-!
# Composition on homotopy fibers

Given (x,p) over y and (y,q) over z, use (x, ap g p ∙ q).
The two computations below use ordinary Σ and J computation.
-/
namespace RSTT.Ordinary
variable {S : Signature} {T : Language S} {n m l : Nat} {B : Base T n}
  {Γ : Ctx S n m} {Θ : Ctx S n l} {A D E : Ty S n m} {σ : TSub S n m l}
  {f g a b x y z u v p q : Tm S n m}

def Derivation.composeArrow (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (D.arrow E)) :
    HasType B Γ (.compose g f) (A.arrow E) :=
  let t := F.regular.out.openPi.1
  .lam t ((G.wkArrow t).applyArrow F.expand)

def Derivation.composeAt (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (D.arrow E))
    (X : HasType B Γ x A) :
    TmEq B Γ ((Tm.compose g f).app x) (g.app (f.app x)) E := by
  let t := X.regular.out
  have e := Derivation.piBeta t ((G.wkArrow t).applyArrow F.expand) X
  rw [Ty.drop_inst, Tm.sub, Tm.drop_inst, Tm.expand_inst] at e
  exact e

def Witness.onBody {d : Tm S n (m+1)} (t : Path B Γ A a b)
    (u : HasType B (Γ.snoc A) d (D.sub TSub.shift)) :
    Path B Γ D (d.sub (TSub.one a)) (d.sub (TSub.one b)) := by
  let z := t.typed.regular.out.openPath
  let h : HasType B Γ (.lam d) (A.arrow D) := .lam z.1 u
  have l := Derivation.piBeta z.1 u z.2.1
  have r := Derivation.piBeta z.1 u z.2.2
  rw [Ty.drop_inst] at l r
  exact (t.ap h).changeEnds l r

namespace ComposeFiber

def splice (D E : Ty S n m) (f g x y z p q : Tm S n m) : Tm S n m :=
  .pair x (.concat E (g.app (f.app x)) (g.app y) z (.ap D E g (f.app x) y p) q)

theorem splice_sub :
    (splice D E f g x y z p q).sub σ = splice (D.sub σ) (E.sub σ) (f.sub σ) (g.sub σ)
      (x.sub σ) (y.sub σ) (z.sub σ) (p.sub σ) (q.sub σ) := by
  simp only [splice, Tm.sub, Tm.ap_sub, Tm.concat_sub]

def both (D E : Ty S n m) (f g y z t q : Tm S n m) :=
  splice D E f g t.fst y z t.snd q

theorem both_sub :
    (both D E f g y z u q).sub σ = both (D.sub σ) (E.sub σ) (f.sub σ) (g.sub σ)
      (y.sub σ) (z.sub σ) (u.sub σ) (q.sub σ) := by
  rw [both, splice_sub]; rfl

variable (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (D.arrow E))
include F G

def raw (X : HasType B Γ x A) (P : HasType B Γ p (.path D (f.app x) y))
    (Q : HasType B Γ q (.path E (g.app y) z)) :
    HasType B Γ (splice D E f g x y z p q) (A.fiber E (.compose g f) z) :=
  (F.composeArrow G).fiberPair X (.conv ((G.ap P).concat Q)
    (.pathEq (.tyRefl Q.regular.out.openPath.1) (.sym (F.composeAt G X))
      (.refl Q.regular.out.openPath.2.2)))

def paired (U : HasType B Γ u (A.fiber D f y)) (Q : HasType B Γ q (.path E (g.app y) z)) :
    HasType B Γ (both D E f g y z u q) (A.fiber E (.compose g f) z) := by
  have P := Derivation.snd U
  rw [Ty.fiberField_inst] at P
  exact raw F G (.fst U) P Q

def rawBeta (X : HasType B Γ x A) :
    TmEq B Γ (splice D E f g x (f.app x) (g.app (f.app x)) (.refl (f.app x))
      (.refl (g.app (f.app x)))) (.pair x (.refl (g.app (f.app x))))
      (A.fiber E (.compose g f) (g.app (f.app x))) := by
  let t := F.applyArrow X
  let s := G.applyArrow t
  let h := (F.composeArrow G).fiber s
  refine h.openSigma.2.pairCongr (.refl X) ?_
  rw [Ty.fiberField_inst]
  exact .eqConv (((G.ap (.introId t)).concatBeta).trans (G.apBeta t))
    (.pathEq (.tyRefl s.regular.out) (.sym (F.composeAt G X)) (.refl s))

omit F G in
/-- β for any body on the two components of a fiber. -/
def fieldsBeta {d : Tm S n (m+2)} (L : IsType B Γ (A.fiber D f y))
    (X : HasType B Γ x A) (P : HasType B Γ p (.path D (f.app x) y))
    (body : HasType B ((Γ.snoc A).snoc (D.fiberField f y)) d (E.sub TSub.dropTwo)) :
    TmEq B Γ (d.sigmaElim (.pair x p)) (d.sub (TSub.two x p)) E := by
  have Y : HasType B Γ p ((D.fiberField f y).sub (TSub.one x)) := by
    rw [Ty.fiberField_inst]; exact P
  have H := body.termCongr L.fieldsRoundTrip
  rw [Tm.sub_id, Ty.sub_id, ← Tm.sub_comp] at H
  have h := H.sym.replaceEq (.two X Y)
  rw [Tm.sub_comp _ TSub.pack, TSub.pack_two, Ty.drop_two] at h
  exact h

omit F G in
def fields {m : Nat} {Γ : Ctx S n m} {A D : Ty S n m} {f y : Tm S n m}
    (L : IsType B Γ (A.fiber D f y)) :
    let Δ := (Γ.snoc A).snoc (D.fiberField f y)
    TypedSubst B Γ Δ TSub.dropTwo ×
    HasType B Δ (.var 1) (A.sub TSub.dropTwo) ×
    HasType B Δ (.var 0) (.path (D.sub TSub.dropTwo)
      (.app (f.sub TSub.dropTwo) (.var 1)) (y.sub TSub.dropTwo)) := by
  let w := L.fieldsCtx
  have t := L.openSigma.2.newest
  simp only [Ty.fiberField, Ty.sub, Tm.expand, Tm.sub, Ty.sub_comp, Tm.sub_comp] at t
  exact ⟨(TypedSubst.shift w.openCtx.1).comp (.shift w), by
    rw [TSub.dropTwo, ← Ty.sub_comp]; exact .var w 1, t⟩

def pairBeta (X : HasType B Γ x A) (P : HasType B Γ p (.path D (f.app x) y))
    (Q : HasType B Γ q (.path E (g.app y) z)) :
    TmEq B Γ (both D E f g y z (.pair x p) q) (splice D E f g x y z p q)
      (A.fiber E (.compose g f) z) := by
  let L := F.fiber P.regular.out.openPath.2.2
  let t := fields L
  have l := F.replace t.1
  have r := G.replace t.1
  have e := Q.replace t.1
  simp only [Judgment.sub, Ty.sub, Tm.sub] at e
  simp only [Judgment.sub, Ty.arrow_sub] at l r
  have a := raw l r t.2.1 t.2.2 e
  rw [← Tm.compose_sub, ← Ty.fiber_sub] at a
  have b := fieldsBeta L X P a
  have e : TSub.comp (TSub.dropTwo : TSub S n m (m+2)) TSub.split = TSub.shift := rfl
  simp only [Tm.sigmaElim, splice_sub, Tm.drop_two, Ty.drop_two,
    Tm.sub_comp _ TSub.dropTwo TSub.split, Ty.sub_comp _ TSub.dropTwo TSub.split,
    e, Tm.drop_inst, Ty.drop_inst] at b
  exact b

end ComposeFiber
end RSTT.Ordinary
