import Foundation.RSTT.Ordinary.Derived.Identity.Concatenation

/-!
# Cancelling transport along a reversed path

Induct on p : y = z, keeping the other path q : x = z in the motive.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {A : Ty S n m}
  {x y z p q : Tm S n m}

theorem Tm.back_sub (A : Ty S n m) (x y p : Tm S n m) (σ : TSub S n m l) :
    (back A x y p).sub σ = back (A.sub σ) (x.sub σ) (y.sub σ) (p.sub σ) := by
  simp only [back, transport_sub, Ty.toPoint_sub, sub]

def Derivation.backBeta (u : HasType B Γ x A) :
    TmEq B Γ (.back A x x (.refl x)) (.refl x) (.path A x x) := by
  rw [← Ty.toPoint_inst]
  exact u.toPoint.transportBeta u (by rw [Ty.toPoint_inst]; exact .introId u)

def Derivation.backCongr (e : TmEq B Γ p q (.path A x y)) :
    TmEq B Γ (.back A x y p) (.back A x y q) (.path A y x) := by
  let a := e.regular.out.1.openPath.2
  rw [← Ty.toPoint_inst]
  exact a.1.toPoint.transportCongr (.refl a.1) a.2 e
    (by rw [Ty.toPoint_inst]; exact .refl (.introId a.1))

def Ty.cancelAt (A : Ty S n m) (x y z p q : Tm S n m) : Ty S n m :=
  .path (.path A x z) (.concat A x y z (.concat A x z y q (.back A y z p)) p) q

def Ty.cancelAll (A : Ty S n m) (x y z p : Tm S n m) : Ty S n m :=
  .pi (.path A x z) ((A.sub TSub.shift).cancelAt (x.sub TSub.shift) (y.sub TSub.shift)
    (z.sub TSub.shift) (p.sub TSub.shift) (.var 0))

theorem Ty.cancelAt_sub (A : Ty S n m) (x y z p q : Tm S n m) (σ : TSub S n m l) :
    (cancelAt A x y z p q).sub σ = cancelAt (A.sub σ) (x.sub σ) (y.sub σ) (z.sub σ)
      (p.sub σ) (q.sub σ) := by
  simp only [cancelAt, sub, Tm.concat_sub, Tm.back_sub]

theorem Ty.cancelAll_sub (A : Ty S n m) (x y z p : Tm S n m) (σ : TSub S n m l) :
    (cancelAll A x y z p).sub σ = cancelAll (A.sub σ) (x.sub σ) (y.sub σ) (z.sub σ)
      (p.sub σ) := by
  simp only [cancelAll, sub, cancelAt_sub, Ty.shift_sub, Tm.shift_sub, Tm.sub]
  rfl

namespace Derivation

def cancelAll (a : HasType B Γ x A) (b : HasType B Γ p (.path A y z)) :
    IsType B Γ (A.cancelAll x y z p) := by
  let h := pathF a.regular.out a b.regular.out.openPath.2.2
  have v := b.wk h
  have r := h.newest
  simp only [Judgment.sub, Ty.sub] at v
  change HasType _ _ _ ((Ty.path A x z).sub TSub.shift) at r
  rw [Ty.sub] at r
  exact .piF h (.pathF r.regular.out ((r.concat v.back).concat v) r)

def cancelBase (a : HasType B Γ x A) (b : HasType B Γ y A) :
    Witness B Γ (A.cancelAll x y y (.refl y)) := by
  let h := pathF a.regular.out a b
  have r : HasType B (Γ.snoc (.path A x y)) (.var 0) ((Ty.path A x y).sub TSub.shift) := h.newest
  rw [Ty.sub] at r
  let e := ((r.concat (introId (b.wk h)).back).concatBeta).trans
    ((concatCongr (.refl r) (b.wk h).backBeta).trans r.concatBeta)
  exact e.toPath.lam

def cancelBack (u : HasType B Γ q (.path A x z)) (v : HasType B Γ p (.path A y z)) :
    Path B Γ (.path A x z) (.concat A x y z (.concat A x z y q (.back A y z p)) p) q := by
  let a := u.regular.out.openPath.2.1
  let b := v.regular.out.openPath.2.1
  let g := b.genericPath
  let w := g.regular.ctx
  let t : TypedSubst B Γ _ TSub.dropTwo := (TypedSubst.shift w.openCtx.1).comp (.shift w)
  have z := Witness.inductPath ((a.replace t).cancelAll g) (by
    simp only [Ty.cancelAll_sub, Tm.sub, Ty.drop_two, Tm.drop_two]
    exact a.cancelBase b) v
  simp only [Ty.cancelAll_sub, Tm.sub, Ty.drop_two, Tm.drop_two] at z
  have r := Derivation.app z.typed u
  simp only [Ty.cancelAt_sub, Ty.drop_inst, Tm.drop_inst, Tm.sub] at r
  exact r.witness

end Derivation
end RSTT.Ordinary
