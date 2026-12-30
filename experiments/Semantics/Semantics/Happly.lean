import Semantics.Fibers
import Foundation.RSTT.Ordinary.Derived.Identity.Homotopy

/-!
# The interpreted map (4.7) on tree fibers

The map acts by the actual annotated term Ordinary.Relative.happly.
Its inverse uses discrete identity and equality of constrained sections.
-/

namespace RSTT.Semantics.Relative.Happly
open Ordinary Interpretation _root_.Semantics.Universes
open RSTT.Ordinary.Relative
noncomputable section

variable {S : Signature} {M : Interpretation S} {G : Ground} {n m : Nat}
  {ρ : M.Env n} {γ : Store M G m} {I : Cube S} {φ ψ : Shape I}
  {X : Ty S (n+1) m} {a : Tm S (n+1) m} {f g : Tm S n m}

def reflexivity (ψ : Shape I) (v : Value M G) : Value M G :=
  .sectionVal ψ fun x _ => .refl (v.atPoint x)

theorem value :
    term ρ γ (happly φ ψ X a f g) = .constant (reflexivity ψ (term ρ γ f)) := by
  simp only [happly, Tm.pathMap, constant, Tm.openSection, term, term_ps, pull_weaken]
  rfl

theorem typed (hf : member ρ γ (.ext φ ψ X a) (term ρ γ f)) :
    member ρ γ ((Ty.path (.ext φ ψ X a) f g).arrow (homotopy φ ψ X a f g))
      (term ρ γ (happly φ ψ X a f g)) := by
  rw [value]
  refine ⟨rfl, fun p hp => ?_⟩
  rw [member_sub]
  change member ρ γ (homotopy φ ψ X a f g) (reflexivity ψ (term ρ γ f))
  have e := hp.2.1
  simp only [homotopy, Tm.openSection, reflexivity, member, term, term_ps, pull_weaken, ← e]
  refine ⟨?_, ?_, ?_⟩
  · congr 1
    funext x hx
    rw [section_beta hx]
  · intro x hx
    rw [section_beta hx]
    exact ⟨hf.2.1 x hx, trivial, rfl⟩
  · intro x hx
    obtain ⟨k,b⟩ := hf.2.2 x hx
    rw [section_beta k, b]
    exact ⟨k,rfl⟩

def applyMap (hf : member ρ γ (.ext φ ψ X a) (term ρ γ f))
    (p : Fiber ρ γ (.path (.ext φ ψ X a) f g)) : Fiber ρ γ (homotopy φ ψ X a f g) :=
  ⟨(term ρ γ (happly φ ψ X a f g)).output, by
    have h := (typed (g := g) hf).2 _ p.property
    rw [member_sub] at h
    exact h⟩

theorem pointwise (h : Fiber ρ γ (homotopy φ ψ X a f g))
    (x : Val M.Carrier) (hx : M.Contains ψ x) :
    (term ρ γ f).atPoint x = (term ρ γ g).atPoint x ∧
    h.val.atPoint x = .refl ((term ρ γ f).atPoint x) := by
  have p := (h.property.2.1 x hx).2
  simp only [Tm.openSection, term, term_ps, pull_weaken] at p
  exact p

theorem equal (hf : member ρ γ (.ext φ ψ X a) (term ρ γ f))
    (hg : member ρ γ (.ext φ ψ X a) (term ρ γ g)) (h : Fiber ρ γ (homotopy φ ψ X a f g)) :
    term ρ γ f = term ρ γ g := by
  refine hf.1.trans (Eq.trans ?_ hg.1.symm)
  congr 1
  funext x hx
  exact (pointwise h x hx).1

def iso (hf : member ρ γ (.ext φ ψ X a) (term ρ γ f))
    (hg : member ρ γ (.ext φ ψ X a) (term ρ γ g)) :
    Iso (Fiber ρ γ (.path (.ext φ ψ X a) f g)) (Fiber ρ γ (homotopy φ ψ X a f g)) where
  toFun := applyMap hf
  invFun h := ⟨.refl (term ρ γ f), hf, equal hf hg h, rfl⟩
  left p := Subtype.ext p.property.2.2.symm
  right h := by
    apply Subtype.ext
    change (term ρ γ (happly φ ψ X a f g)).output = h.val
    rw [value]
    refine Eq.trans ?_ h.property.1.symm
    change reflexivity ψ (term ρ γ f) = _
    unfold reflexivity
    congr 1
    funext x hx
    exact (pointwise h x hx).2.symm

end
end RSTT.Semantics.Relative.Happly
