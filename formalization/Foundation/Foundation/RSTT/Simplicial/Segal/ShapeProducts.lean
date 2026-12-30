import Foundation.RSTT.Simplicial.Segal.Products
import Foundation.RSTT.Ordinary.Derived.Extension.ShapeExchange
import Foundation.RSTT.Ordinary.Derived.Identity.Converse

/-!
# RS 5.6 for a shape index

The relative function extensionality instance has empty boundary.
The base B and the family Y can depend on ambient parameters.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z w f g h k a b c d : Tm sig n m} {σ : TSub sig n m l}

variable {I : Cube sig} {K : Shape I} {Y : Ty sig (n+1) m}

def shapeData (w : WFContext B Γ) (y : IsType (B.over K) (Γ.ps .weaken) Y)
    (u : HasType B Γ k (.diagram horn₂₁ (.shapePi K Y))) :
    ShapeExchange B Γ horn₂₁ triangle K Y k.openSection :=
  ⟨horn₂₁InSimplex, w, y, u.openSection⟩

def shapeAt (w : WFContext B Γ) (y : IsType (B.over K) (Γ.ps .weaken) Y)
    (s : Witness (B.over K) (Γ.ps .weaken) (isSegal Y))
    (u : HasType B Γ k (.diagram horn₂₁ (.shapePi K Y)))
    (ax : Witness B Γ (.relativeFunext (.empty I) K
      (ShapeExchange.face Y horn₂₁ triangle k.openSection) .abort)) :
    Contr B Γ (filling (.shapePi K Y) k) :=
  let d := shapeData w y u
  let c := d.right.contract ax (openFilling s d.boundaryBody)
  (JudgmentalRetract.mk d.iso.forward d.iso.backward d.iso.left).contract c

def shapePremise (K : Shape I) (Y : Ty sig (n+1) m) : Ty sig n (m+1) :=
  .relativeFunext (.empty I) K
    (ShapeExchange.face (Y.sub TSub.shift) horn₂₁ triangle (Tm.var 0).openSection) .abort

def shapePremiseData (w : WFContext B Γ) (y : IsType (B.over K) (Γ.ps .weaken) Y) :
    ExtensionData B (Γ.snoc (.diagram horn₂₁ (.shapePi K Y))) (.empty I) K
      (ShapeExchange.face (Y.sub TSub.shift) horn₂₁ triangle (Tm.var 0).openSection) .abort := by
  let l := Diagram.form horn₂₁ (emptyData w y).form
  have v := l.newest
  rw [Ty.diagram_sub] at v
  exact (shapeData l.extend (y.weaken (l.extend.rebase (.enter w.wf K))) v).right

def segalShapeAt (w : WFContext B Γ) (y : IsType (B.over K) (Γ.ps .weaken) Y)
    (s : Witness (B.over K) (Γ.ps .weaken) (isSegal Y))
    (ax : Witness B (Γ.snoc (.diagram horn₂₁ (.shapePi K Y))) (shapePremise K Y)) :
    Witness B Γ (isSegal (.shapePi K Y)) := by
  let p := (emptyData w y).form
  let l := Diagram.form horn₂₁ p
  let h := l.extend.rebase (.enter w.wf K)
  have v := l.newest
  rw [Ty.diagram_sub] at v
  have q := s.typed.weaken h
  simp only [Judgment.sub, isSegal_sub] at q
  exact fromGeneric p (shapeAt l.extend (y.weaken h) q.witness v ax)

/-- Shape-indexed 5.6 follows from local 4.6 for the empty inclusion. -/
def segalShape (w : WFContext B Γ) (y : IsType (B.over K) (Γ.ps .weaken) Y)
    (s : Witness (B.over K) (Γ.ps .weaken) (isSegal Y))
    (ax : Relative.Funext B Γ (.empty I) K) :
    Witness B Γ (isSegal (.shapePi K Y)) :=
  segalShapeAt w y s (ax.atFamily (.next .here) (shapePremiseData w y))


/-- Ordinary weak funext as a local scheme for arbitrary families above Γ. -/
structure WeakFunext {S : Signature} {T : Language S} (B : Base T n) (Γ : Ctx S n m) where
  atFamily : ∀ {l} {Δ : Ctx S n l} {U P}, Relative.Above Γ Δ →
    IsType B (Δ.snoc U) P → Witness B Δ (U.weakFunext P)

variable {X : Ty sig n m} {Z : Ty sig n (m+1)}

/-- The implication of 5.6 for types, abstracted over the proof
of pointwise Segalness. The only invocation of ordinary weak funext
is at the family of fillers under the free horn. -/
def theorem56Pi (y : IsType B (Γ.snoc X) Z) (ax : WeakFunext B Γ) :
    Witness B Γ ((Ty.pi X (isSegal Z)).arrow (isSegal (.pi X Z))) := by
  let t := y.regular.ctx.openCtx.2
  let p := Derivation.piF t (segalForm y)
  have s := p.newest
  rw [Ty.sub, isSegal_sub] at s
  let r := s.expand
  let a := r.regular.out.openPi.1
  refine Witness.lam ?_
  rw [isSegal_sub, Ty.sub]
  refine segalPi a r.witness ?_
  let d := piPremiseFamily a
  exact ax.atFamily (.next (.next .here)) d

/-- Shape-indexed 5.6, abstracted over the shape family of witnesses. -/
def theorem56Shape (w : WFContext B Γ) (y : IsType (B.over K) (Γ.ps .weaken) Y)
    (ax : Relative.Funext B Γ (.empty I) K) :
    Witness B Γ ((Ty.shapePi K (isSegal Y)).arrow (isSegal (.shapePi K Y))) := by
  let p := (emptyData w (segalForm y)).form
  have s := p.newest
  rw [Ty.sub, isSegal_sub] at s
  let r := s.openSection
  let a := r.regular.out.openPi.1
  refine Witness.lam ?_
  rw [isSegal_sub]
  exact segalShapeAt p.extend a r.witness
    (ax.atFamily (.next (.next .here)) (shapePremiseData p.extend a))

end RSTT.Simplicial.Segal
