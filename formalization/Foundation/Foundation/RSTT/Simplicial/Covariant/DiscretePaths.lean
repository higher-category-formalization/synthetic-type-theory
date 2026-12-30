import Foundation.RSTT.Simplicial.Covariant.Covariance

/-!
# RS 8.20 directly from relative function extensionality

Based induction reduces the start of the path-valued line to reflexivity.
Its type is then the relative homotopy from a constant ray to itself.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l}
  {A D E : Ty S n m} {P : Ty S n (m+1)}
  {x y u v p f : Tm S n m}

def Witness.pushContr (g : HasType B Γ f (A.arrow D)) (e : Witness B Γ (A.isEquiv D f))
    (d : Contr B Γ A) : Contr B Γ D := by
  let t := g.applyArrow d.center
  let r := t.regular.out
  have w := e.wk r
  rw [Ty.isEquiv_sub] at w
  let k := w.preimage r.newest
  exact contract t ((((d.weakenContr r).line k.1.typed).ap (g.wkArrow r)).concat k.2)

def Witness.uniqueLine (d : Contr B Γ A) (e : HasType B Γ p (.path A x y)) :
    Path B Γ (.path A x y) (.connect A d.term x y) p := by
  let a := e.regular.out.openPath.2.1
  let h := a.genericPath
  let z := h.regular.out.openPath
  have k : HasType _ _ (d.term.sub TSub.dropTwo) (A.isContr.sub TSub.dropTwo) :=
    d.typed.replace (.comp (.shift a.regular.out.extend) (.shift a.fromPoint.extend))
  rw [Ty.isContr_sub] at k
  let t := k.connect z.2.1 z.2.2
  let M := Derivation.pathF h.regular.out t h
  have r := Witness.inductPath M (by
    simp only [Ty.sub, Tm.connect_sub, Ty.drop_two, Tm.drop_two]
    exact d.typed.connectSelf a) e
  simp only [Ty.sub, Tm.connect_sub, Ty.drop_two, Tm.drop_two] at r
  exact r

def Witness.pathContr (d : Contr B Γ A) (a : HasType B Γ x A) (b : HasType B Γ y A) :
    Contr B Γ (.path A x y) := by
  let t := Derivation.pathF a.regular.out a b
  have r := t.newest
  rw [Ty.sub] at r
  refine contract (d.typed.connect a b) ?_
  rw [Tm.connect_sub]
  exact (d.weakenContr t).uniqueLine r

end RSTT.Ordinary

namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}
  {l : Nat} {Δ : Ctx sig n l} {σ : TSub sig n m l}
  {Y : Ty sig (n+1) m} {P : Ty sig n (m+1)} {s : Point sig n}

def reflRays (d : Witness B Γ (isLocal A)) (a : HasType B Γ x A)
    (ax : Relative.Funext B Γ lo line) :
    Contr B Γ (rays (.path A x x) (.refl x)) := by
  let k := (constantLine a).start
  let w := k.ctx
  let r := a.rebase (.enter w.wf line)
  let t := k.intro r (.refl k.boundary)
  let b := k.openIntro r (.refl k.boundary)
  let e := Relative.happlyEquiv t t (ax.atFamily .here (Relative.basedPair t).leftData)
  let h := Witness.pushContr (Relative.happlyTyped t t) e ((localAt d a).pathContr t t)
  refine h.convertContr (.extEq k.inclusion w (.pathEq (.tyRefl k.family) b b) ?_)
  exact .refl h.center.regular.out.openExt.boundary

def pathRays (d : Witness B Γ (isLocal A)) (t : HasType B Γ f (.path A x y))
    (ax : Relative.Funext B Γ lo line) : Contr B Γ (rays (.path A x y) f) := by
  let a := t.regular.out.openPath.2.1
  let h := a.genericPath
  let M := (constantLine h).start.form.isContr
  change IsType _ _ (rays (.path (A.sub TSub.dropTwo) (x.sub TSub.dropTwo) (.var 1)) (.var 0)).isContr at M
  have u := Witness.inductPath M (by
    rw [Ty.isContr_sub, rays_sub, Ty.sub, Ty.drop_two, Tm.drop_two]
    exact reflRays d a ax) t
  rw [Ty.isContr_sub, rays_sub, Ty.sub, Ty.drop_two, Tm.drop_two] at u
  exact u

def discretePaths (d : Witness B Γ (isDiscrete A)) (a : HasType B Γ x A) (b : HasType B Γ y A)
    (ax : Relative.Funext B Γ lo line) : Witness B Γ (isDiscrete (.path A x y)) := by
  let t := Derivation.pathF a.regular.out a b
  have h := t.newest
  rw [Ty.sub] at h
  have v := (localOfDiscrete d).wk t
  rw [isLocal_sub] at v
  let u := pathRays v h ⟨fun i z => ax.atFamily (aboveTrans (.next .here) i) z⟩
  refine discreteOfLocal (A := .path A x y) ?_
  unfold isLocal
  rw [Ty.sub]
  exact u.lam

end RSTT.Simplicial.Segal
