import Foundation.RSTT.Ordinary.Derived.Identity.Converse

/-!
# Truncation and extension types

The external index k denotes level k − 2. All quantifiers over points
of ordinary types, including both endpoints at each successor, are Π
binders in the object theory.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {I : Cube S} {φ ψ : Shape I}

section
variable {A : Ty S n m}

def Ty.truncated : (k : Nat) → {m : Nat} → Ty S n m → Ty S n m
  | 0, _, A => A.isContr
  | k+1, _, A => .pi A (.pi (A.sub TSub.shift)
      (truncated k ((A.sub TSub.shift).fromPoint (.var 0))))

theorem Ty.truncated_sub (k : Nat) (A : Ty S n m) (σ : TSub S n m l) :
    (A.truncated k).sub σ = (A.sub σ).truncated k := by
  induction k generalizing m l with
  | zero => exact Ty.isContr_sub _ _
  | succ k ih =>
    rw [truncated, sub, sub, ih, fromPoint_sub, shift_sub, truncated]
    rfl

def Derivation.truncated (h : IsType B Γ A) (k : Nat) : IsType B Γ (A.truncated k) := by
  induction k generalizing m with
  | zero => exact h.isContr
  | succ k ih => exact .piF h (.piF (h.wk h) (ih h.newest.fromPoint))

abbrev Truncated (B : Base T n) (Γ : Ctx S n m) (k : Nat) (A : Ty S n m) :=
  Witness B Γ (A.truncated k)

variable {k : Nat} {D : Ty S n m} {f : Tm S n m}

def Witness.truncatedPaths {x y : Tm S n m} (w : Truncated B Γ (k+1) A) (u : HasType B Γ x A)
    (v : HasType B Γ y A) : Truncated B Γ k (.path A x y) := by
  have a : HasType B Γ w.term (.pi A (.pi (A.sub TSub.shift)
      (((A.sub TSub.shift).fromPoint (.var 0)).truncated k))) := w.typed
  have b := Derivation.app a u
  rw [Ty.sub, Ty.truncated_sub, Ty.fromPoint_sub, Ty.drop_inst] at b
  have c := Derivation.app b v
  rw [Ty.truncated_sub, Ty.fromPoint_inst] at c
  exact c.witness

namespace Truncation

/-- A contravariant comparison on paths obtained directly from the
fiber over f(x). Its total space is contractible by the given equivalence. -/
def compare {x y : Tm S n m} (u : HasType B Γ f (A.arrow D)) (eqv : Witness B Γ (A.isEquiv D f))
    (a : HasType B Γ x A) (b : HasType B Γ y A) :
    Σ r : Witness B Γ ((Ty.path A x y).arrow (.path D (f.app y) (f.app x))),
      Witness B Γ ((Ty.path A x y).isEquiv (.path D (f.app y) (f.app x)) r.term) := by
  let d := u.applyArrow a
  let h := (u.fiber d).openSigma.2
  have z : HasType B Γ (.refl (f.app x)) ((D.fiberField f (f.app x)).sub (TSub.one x)) := by
    rw [Ty.fiberField_inst]
    exact .introId d
  have m := h.pathMap a z b
  have e := Total.pathMapEquiv (eqv.atFiber d) a z b
  rw [Ty.fiberField_inst] at m e
  exact ⟨m.witness, e⟩

def pullContr (u : HasType B Γ f (A.arrow D)) (eqv : Witness B Γ (A.isEquiv D f))
    (d : Contr B Γ D) : Contr B Γ A := by
  let a := (eqv.preimage d.center).1
  let t := a.typed.regular.out
  have v := eqv.wk t
  rw [Ty.isEquiv_sub] at v
  let s := u.wkArrow t
  let p := compare s v (a.typed.wk t) t.newest
  let q := (d.weakenContr t).join (s.applyArrow t.newest) (s.applyArrow (a.typed.wk t))
  exact contract a.typed (p.2.preimage q.typed).1

/-- Pull back any finite truncation bound along an equivalence. -/
def pull (u : HasType B Γ f (A.arrow D)) (eqv : Witness B Γ (A.isEquiv D f))
    (d : Truncated B Γ k D) : Truncated B Γ k A := by
  induction k generalizing m with
  | zero => exact pullContr u eqv d
  | succ k ih =>
    let t := u.regular.out.openPi.1
    let v := t.wk t
    have e := (eqv.wk t).wk v
    rw [Ty.isEquiv_sub, Ty.isEquiv_sub] at e
    have w := (d.wk t).wk v
    rw [Ty.truncated_sub, Ty.truncated_sub] at w
    let s := (u.wkArrow t).wkArrow v
    let i := t.newest.wk v
    let j := v.newest
    let z := compare s e i j
    let r := w.truncatedPaths (s.applyArrow j) (s.applyArrow i)
    exact (ih z.1.typed z.2 r).lam.lam

end Truncation

end

variable {k : Nat} {X : Ty S (n+1) m} {a : Tm S (n+1) m}

namespace Relative

/-- Proposition 4.12 at an arbitrary level, with pointwise evidence
as an open term. 4.6 is used directly at level −2 and via 4.8(i)
for the family of paths at higher levels. -/
def truncateExtension {r : Nat} {Δ : Ctx S n r} (ax : Funext B Δ φ ψ)
    (w : Above Δ Γ) (h : ExtensionData B Γ φ ψ X a)
    (d : Truncated (B.over ψ) (Γ.ps .weaken) k X) :
    Truncated B Γ k (.ext φ ψ X a) := by
  induction k generalizing m with
  | zero => exact h.contract (ax.atFamily w h) d
  | succ k ih =>
    let t := h.form
    let v := t.wk t
    have u := t.newest.wk v
    have z := v.newest
    simp only [Judgment.sub, Ty.sub] at u z
    let W := v.extend.rebase (.enter h.ctx.wf ψ)
    have p := d.typed.weaken (t.extend.rebase (.enter h.ctx.wf ψ))
    have q := p.weaken W
    simp only [Judgment.sub, Ty.truncated_sub] at q
    let e := q.witness.truncatedPaths u.openSection z.openSection
    have L := ((basedPair u).secondData z).form
    rw [Ty.fromPoint_inst] at L
    let R := ih w.next.next L.openExt e
    let E := happlyEquiv u z (ax.atFamily w.next.next (basedPair u).leftData)
    exact (Truncation.pull (happlyTyped u z) E R).lam.lam

/-- Internal implication for a section of k-truncation witnesses. -/
def truncationRule (ax : Funext B Γ φ ψ) (h : ExtensionData B Γ φ ψ X a) (k : Nat) :
    Witness B Γ ((Ty.shapePi ψ (X.truncated k)).arrow ((Ty.ext φ ψ X a).truncated k)) := by
  let t := (emptyData h.ctx (h.family.truncated k)).form
  have u := h.form.wk t
  simp only [Judgment.sub, Ty.sub] at u
  have c := t.newest
  simp only [Ty.sub, Ty.truncated_sub] at c
  refine Witness.lam ?_
  rw [Ty.truncated_sub, Ty.sub]
  exact truncateExtension ax (.next .here) u.openExt c.openSection.witness

end Relative

end RSTT.Ordinary
