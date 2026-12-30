import Foundation.RSTT.Simplicial.Covariant.RepresentableCancel

/-!
# Covariance implies the Segal condition

The projection to the lower triangle has a judgmental section by taking
the second degeneracy as the upper triangle. This is where assuming the
5.10 equivalence would be circular.
-/
namespace RSTT.Simplicial.Segal.Representable

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z f g h k a b c d u v r : Tm sig n m} {σ : TSub sig n m l}
  {s t : Point sig n} {I : Cube sig} {K : Shape I}

theorem second_sub (k : Tm sig n m) (σ : TSub sig n m l) :
    (secondDegeneracy k).sub σ = secondDegeneracy (k.sub σ) := by
  simp only [secondDegeneracy, Tm.sub, Tm.mixed]

def includeCell (d : Tm sig n m) := join d.snd (secondDegeneracy d.fst)

def readCell (d : Tm sig n m) := Tm.pair (diag d) (below d)

theorem includeCell_sub (d : Tm sig n m) (σ : TSub sig n m l) :
    (includeCell d).sub σ = includeCell (d.sub σ) := by
  rw [includeCell, join_sub, second_sub]
  rfl

theorem readCell_sub (d : Tm sig n m) (σ : TSub sig n m l) :
    (readCell d).sub σ = readCell (d.sub σ) := by
  simp only [readCell, diag, below, run, Tm.sub, Tm.mixed]

def asHalves (U : Edge B Γ A x y f) (V : Edge B Γ A y z g)
    (p : HasType B Γ d (composites A x z f g)) :
    Halves B Γ A x y z f g d.fst d.fst d.snd (secondDegeneracy d.fst) :=
  let r := Edge.mk U.src V.tgt (Derivation.fst p)
  ⟨⟨U,V,r,Segal.witness p⟩, ⟨idEdge U.src,r,r,rightTriangle r⟩⟩

def retract (U : Edge B Γ A x y f) (V : Edge B Γ A y z g) :
    JudgmentalRetract B Γ (composites A x z f g) (squares A x f g)
      (.lam (includeCell (.var 0))) (.lam (readCell (.var 0))) := by
  let p := compositeForm U V
  let q := squaresForm U V
  have i := p.newest
  have j := q.newest
  rw [composites_sub] at i
  rw [squares_sub] at j
  let H := asHalves (U.wk p) (V.wk p) i
  let L := SquareLift.mk (U.wk q) (V.wk q) j
  refine .ofBodies ?_ ?_ ?_
  · rw [squares_sub]; exact H.typed
  · rw [composites_sub]; exact L.cut
  · rw [composites_sub, readCell_sub]
    exact H.cancelPair.sym.trans (Derivation.sigmaEta i).sym

def fromCovariant (U : Edge B Γ A x y f) (V : Edge B Γ A y z g)
    (c : Covariant B Γ A (outgoing A x)) : Contr B Γ (composites A x z f g) := by
  have e := c.liftEdge V (u := f) (by rw [fiberAt, outgoing_inst]; exact U.arrow)
  rw [through_outgoing] at e
  exact (retract U V).contract e

def toSegal (T : IsType B Γ A)
    (c : ∀ {l} {Δ : Ctx sig n l} {σ : TSub sig n m l} {x : Tm sig n l},
      TypedSubst B Γ Δ σ → HasType B Δ x (A.sub σ) →
      Covariant B Δ (A.sub σ) (outgoing (A.sub σ) x)) :
    Witness B Γ (isSegal A) :=
  introduce T fun e U V => fromCovariant U V (c e U.src)

end RSTT.Simplicial.Segal.Representable
