import Foundation.RSTT.Ordinary.Derived.Identity.Based

/-!
# Homotopy fibers and equivalences

The fiber of f at y consists of x and a path f(x) = y.
An equivalence is witnessed by a contraction of each such fiber.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l}
  {A D E : Ty S n m} {P : Ty S n (m+1)} {C : Ty S n (m+2)}
  {a b c d p q f : Tm S n m}

def Ty.fiberField (D : Ty S n m) (f b : Tm S n m) : Ty S n (m+1) :=
  .path (D.sub TSub.shift) f.expand (b.sub TSub.shift)

def Ty.fiber (A D : Ty S n m) (f b : Tm S n m) : Ty S n m :=
  .sigma A (D.fiberField f b)

def Ty.isEquiv (A D : Ty S n m) (f : Tm S n m) : Ty S n m :=
  .pi D ((A.sub TSub.shift).fiber (D.sub TSub.shift) (f.sub TSub.shift) (.var 0)).isContr

theorem Tm.expand_inst (f a : Tm S n m) :
    f.expand.sub (TSub.one a) = f.app a := by
  rw [expand, sub, drop_inst]
  rfl

theorem Ty.fiberField_inst (D : Ty S n m) (f b a : Tm S n m) :
    (D.fiberField f b).sub (TSub.one a) = .path D (f.app a) b := by
  rw [fiberField, sub, drop_inst, Tm.expand_inst, Tm.drop_inst]

theorem Ty.fiber_sub (A D : Ty S n m) (f b : Tm S n m) (σ : TSub S n m l) :
    (A.fiber D f b).sub σ = (A.sub σ).fiber (D.sub σ) (f.sub σ) (b.sub σ) := by
  simp only [fiber, fiberField, sub, shift_sub, Tm.shift_sub, Tm.expand_sub]

theorem Ty.isEquiv_sub (A D : Ty S n m) (f : Tm S n m) (σ : TSub S n m l) :
    (A.isEquiv D f).sub σ = (A.sub σ).isEquiv (D.sub σ) (f.sub σ) := by
  rw [isEquiv, sub, isContr_sub, fiber_sub, shift_sub, shift_sub, Tm.shift_sub]
  rfl

def Derivation.wkArrow (g : HasType B Γ f (A.arrow D)) (t : IsType B Γ E) :
    HasType B (Γ.snoc E) (f.sub TSub.shift) ((A.sub TSub.shift).arrow (D.sub TSub.shift)) := by
  rw [← Ty.arrow_sub]
  exact g.wk t

def Derivation.fiber (g : HasType B Γ f (A.arrow D)) (y : HasType B Γ b D) :
    IsType B Γ (A.fiber D f b) :=
  let t := g.regular.out.openPi.1
  .sigmaF t (.pathF (y.regular.out.wk t) g.expand (y.wk t))

def Derivation.fiberPair (g : HasType B Γ f (A.arrow D))
    (x : HasType B Γ a A) (q : HasType B Γ p (.path D (f.app a) b)) :
    HasType B Γ (.pair a p) (A.fiber D f b) := by
  let h := g.fiber q.regular.out.openPath.2.2
  exact .pair x.regular.out h.openSigma.2 x (by rw [Ty.fiberField_inst]; exact q)

def Derivation.isEquiv (g : HasType B Γ f (A.arrow D)) (h : IsType B Γ D) :
    IsType B Γ (A.isEquiv D f) :=
  .piF h ((g.wkArrow h).fiber h.newest).isContr

def Witness.atFiber (u : Witness B Γ (A.isEquiv D f)) (y : HasType B Γ b D) :
    Contr B Γ (A.fiber D f b) := by
  have h := Derivation.app u.typed y
  rw [Ty.isContr_sub, Ty.fiber_sub, Ty.drop_inst, Ty.drop_inst, Tm.drop_inst] at h
  exact h.witness

def Witness.preimage (u : Witness B Γ (A.isEquiv D f)) (y : HasType B Γ b D) :
    Σ x : Witness B Γ A, Path B Γ D (f.app x.term) b := by
  let c := (u.atFiber y).center
  have q := Derivation.snd c
  rw [Ty.fiberField_inst] at q
  exact ⟨(Derivation.fst c).witness, q.witness⟩

end RSTT.Ordinary
