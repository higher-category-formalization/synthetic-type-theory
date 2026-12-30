import Foundation.RSTT.Ordinary.Derived.Identity.Extensionality

/-!
# Abstracting over Axiom 4.6

These internal functions use an ordinary bound variable for the exact
instance of 4.6 required by the argument. They have no external witness
parameter and remain open in the context of the original problem.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {I : Cube S} {φ ψ : Shape I}
  {X : Ty S (n+1) m} {a b e : Tm S (n+1) m} {f g p : Tm S n m}

section
variable {A D : Ty S n m}

/-- Choose the first projection of the center of each fiber. -/
def Witness.inverseMap (u : Witness B Γ (A.isEquiv D f)) (h : IsType B Γ D) :
    Witness B Γ (D.arrow A) := by
  have k := u.wk h
  rw [Ty.isEquiv_sub] at k
  exact ((k.preimage h.newest).1).lam

end

namespace Relative

theorem family_sub (φ ψ : Shape I) (X : Ty S (n+1) m) (a : Tm S (n+1) m)
    (f : Tm S n m) (σ : TSub S n m l) :
    (family φ ψ X a f).sub (TSub.lift σ) =
      family φ ψ (X.sub (TSub.ps .weaken σ)) (a.sub (TSub.ps .weaken σ)) (f.sub σ) := by
  have t := Ty.sigmaExt_sub φ ψ X (X.fromPoint f.openSection) a (.refl a) σ
  simp only [Ty.sigmaExt, Ty.sub, Ty.fromPoint_sub, Tm.openSection_sub, Tm.sub] at t
  exact (Ty.sigma.inj t).2

theorem happly_sub (φ ψ : Shape I) (X : Ty S (n+1) m) (a : Tm S (n+1) m)
    (f g : Tm S n m) (σ : TSub S n m l) :
    (happly φ ψ X a f g).sub σ =
      happly φ ψ (X.sub (TSub.ps .weaken σ)) (a.sub (TSub.ps .weaken σ)) (f.sub σ) (g.sub σ) := by
  simp only [happly, Tm.pathMap_sub, family_sub, constant, Ty.sub, Tm.sub, Tm.openSection_sub]

theorem homotopy_sub (φ ψ : Shape I) (X : Ty S (n+1) m) (a : Tm S (n+1) m)
    (f g : Tm S n m) (σ : TSub S n m l) :
    (homotopy φ ψ X a f g).sub σ =
      homotopy φ ψ (X.sub (TSub.ps .weaken σ)) (a.sub (TSub.ps .weaken σ)) (f.sub σ) (g.sub σ) := by
  simp only [homotopy, Ty.sub, Tm.sub, Tm.openSection_sub]

theorem premise_sub (φ ψ : Shape I) (X : Ty S (n+1) m) (a : Tm S (n+1) m)
    (f : Tm S n m) (σ : TSub S n m l) :
    (premise φ ψ X a f).sub σ =
      premise φ ψ (X.sub (TSub.ps .weaken σ)) (a.sub (TSub.ps .weaken σ)) (f.sub σ) := by
  simp only [premise, Ty.relativeFunext_sub, PathEnd.space_sub, Tm.openSection_sub, Tm.sub]

def premiseForm (u : HasType B Γ f (.ext φ ψ X a)) : IsType B Γ (premise φ ψ X a f) :=
  (basedPair u).leftData.relativeFunext

/-- 4.8(i) as an implication between object types. -/
def equivalenceRule (u : HasType B Γ f (.ext φ ψ X a)) (v : HasType B Γ g (.ext φ ψ X a)) :
    Witness B Γ ((premise φ ψ X a f).arrow
      ((Ty.path (.ext φ ψ X a) f g).isEquiv (homotopy φ ψ X a f g) (happly φ ψ X a f g))) := by
  let t := premiseForm u
  have ax := t.newest
  rw [premise_sub] at ax
  refine Witness.lam ?_
  rw [Ty.isEquiv_sub, Ty.sub, Ty.sub, homotopy_sub, happly_sub]
  exact happlyEquiv (u.wk t) (v.wk t) ax.witness

/-- 4.8(ii), abstracted over both the premise and the relative homotopy. -/
def funextRule (u : HasType B Γ f (.ext φ ψ X a)) (v : HasType B Γ g (.ext φ ψ X a)) :
    Witness B Γ ((premise φ ψ X a f).arrow
      ((homotopy φ ψ X a f g).arrow (.path (.ext φ ψ X a) f g))) := by
  have k := (equivalenceRule u v).typed.expand.witness
  rw [Ty.isEquiv_sub] at k
  have H := (basedPair u).fiber.instantiate v.regular.ctx v
  change IsType _ _ ((family φ ψ X a f).sub (TSub.one g)) at H
  rw [family_inst] at H
  refine Witness.lam ?_
  rw [Ty.arrow_sub]
  exact k.inverseMap (H.wk (premiseForm u))

end Relative

/-- 4.10, returning an extension and a dependent extension of paths. -/
def HomotopyExtension.rule (h : ExtensionData B Γ φ ψ X a)
    (v : HasType (B.over ψ) (Γ.ps .weaken) b X)
    (q : HasType (B.over φ) (Γ.ps .weaken) e (.path X a b)) :
    Witness B Γ ((Ty.relativeFunext φ ψ (PathEnd.right.space X b) (.pair a e)).arrow
      (.sigmaExt φ ψ X (X.toPoint b) a e)) := by
  have t : IsType B Γ (.relativeFunext φ ψ (PathEnd.right.space X b) (.pair a e)) :=
    (data h v q).leftData.relativeFunext
  have ax := t.newest
  rw [Ty.relativeFunext_sub, PathEnd.space_sub, Tm.sub] at ax
  have w := t.extend
  have V := v.weaken (w.rebase (.enter h.ctx.wf ψ))
  have Q := q.weaken (w.rebase (.enter h.ctx.wf φ))
  refine Witness.lam ?_
  rw [Ty.sigmaExt_sub, Ty.toPoint_sub]
  exact pair (h.form.weaken w).openExt V Q ax.witness

end RSTT.Ordinary
