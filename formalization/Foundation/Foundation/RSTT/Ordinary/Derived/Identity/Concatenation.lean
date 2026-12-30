import Foundation.RSTT.Ordinary.Derived.Identity.Projection

/-!
# Computation, congruence and units of path concatenation

The raw term agrees with Witness.concat. The right unit computes
judgmentally. The left unit is a path obtained by J.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {A D : Ty S n m}
  {a b c f p q r s : Tm S n m}

def Tm.concat (A : Ty S n m) (a b c p q : Tm S n m) : Tm S n m :=
  .transport A (A.fromPoint a) b c q p

theorem Tm.concat_sub (A : Ty S n m) (a b c p q : Tm S n m) (σ : TSub S n m l) :
    (concat A a b c p q).sub σ = concat (A.sub σ)
      (a.sub σ) (b.sub σ) (c.sub σ) (p.sub σ) (q.sub σ) := by
  rw [concat, transport_sub, Ty.fromPoint_sub]
  rfl

theorem Tm.ap_sub (A D : Ty S n m) (f a b p : Tm S n m) (σ : TSub S n m l) :
    (ap A D f a b p).sub σ = ap (A.sub σ) (D.sub σ)
      (f.sub σ) (a.sub σ) (b.sub σ) (p.sub σ) := by
  simp only [ap, transport_sub, Ty.imagePath, Ty.sub, Ty.shift_sub, Tm.shift_sub,
    Tm.expand_sub, Tm.sub]

namespace Derivation

def concat (u : HasType B Γ p (.path A a b)) (v : HasType B Γ q (.path A b c)) :
    HasType B Γ (.concat A a b c p q) (.path A a c) := by
  let x := u.regular.out.openPath.2.1
  rw [← Ty.fromPoint_inst]
  exact x.fromPoint.transport v (by rw [Ty.fromPoint_inst]; exact u)

def concatBeta (u : HasType B Γ p (.path A a b)) :
    TmEq B Γ (.concat A a b b p (.refl b)) p (.path A a b) := by
  let x := u.regular.out.openPath.2
  rw [← Ty.fromPoint_inst]
  exact x.1.fromPoint.transportBeta x.2 (by rw [Ty.fromPoint_inst]; exact u)

def concatCongr (u : TmEq B Γ p r (.path A a b)) (v : TmEq B Γ q s (.path A b c)) :
    TmEq B Γ (.concat A a b c p q) (.concat A a b c r s) (.path A a c) := by
  let x := u.regular.out.1.openPath.2
  let y := v.regular.out.1.openPath.2.2
  rw [← Ty.fromPoint_inst]
  exact x.1.fromPoint.transportCongr (.refl x.2) y v (by rw [Ty.fromPoint_inst]; exact u)

def apCongr (k : HasType B Γ f (A.arrow D)) (u : TmEq B Γ p q (.path A a b)) :
    TmEq B Γ (.ap A D f a b p) (.ap A D f a b q) (.path D (f.app a) (f.app b)) := by
  let x := u.regular.out.1.openPath.2
  let v := k.applyArrow x.1
  rw [← Ty.imagePath_inst]
  exact (k.imagePath x.1).transportCongr (.refl x.1) x.2 u
    (by rw [Ty.imagePath_inst]; exact .refl (.introId v))

def concatLeft (u : HasType B Γ p (.path A a b)) :
    Path B Γ (.path A a b) (.concat A a a b (.refl a) p) p := by
  let x := u.regular.out.openPath.2.1
  let y := x.genericPath
  let h := Derivation.pathF y.regular.out
    ((Derivation.introId y.regular.out.openPath.2.1).concat y) y
  have t := Witness.inductPath h (by
    simp only [Ty.sub, Tm.concat_sub, Tm.sub, Ty.drop_two, Tm.drop_two]
    exact (Derivation.introId x).concatBeta.toPath) u
  simp only [Ty.sub, Tm.concat_sub, Tm.sub, Ty.drop_two, Tm.drop_two] at t
  exact t

end Derivation
end RSTT.Ordinary
