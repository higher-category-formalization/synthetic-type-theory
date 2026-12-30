import Foundation.RSTT.Simplicial.Segal.Units

/-!
# Reading triangles as paths (RS 5.10–5.12)

Use the actual map defined by based path induction. Its value at
reflexivity is fixed before invoking contractibility of the total space.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {x y z w f g h k a b c d : Tm sig n m} {σ : TSub sig n m l}

/-- Raw specialization at a composable pair. Keeping the term visible
lets us compute its restrictions and compare two choices of inputs. -/
def chosen (c x y z f g : Tm sig n m) : Tm sig n m :=
  ((((c.app x).app y).app z).app f).app g

def comp (c x y z f g : Tm sig n m) : Tm sig n m :=
  (chosen c x y z f g).fst.fst

def cell (c x y z f g : Tm sig n m) : Tm sig n m :=
  (chosen c x y z f g).fst.snd

def composeEdge (s : HasType B Γ c (isSegal A)) (u : Edge B Γ A x y f)
    (v : Edge B Γ A y z g) : Edge B Γ A x z (comp c x y z f g) :=
  ⟨u.src, v.tgt, composite (specialize s.witness u v)⟩

def composeCell (s : HasType B Γ c (isSegal A)) (u : Edge B Γ A x y f)
    (v : Edge B Γ A y z g) :
    HasType B Γ (cell c x y z f g) (hom₂ A f g (comp c x y z f g)) :=
  compWitness (specialize s.witness u v)

def triangleMap (A : Ty sig n m) (x z f g a d h : Tm sig n m) : Tm sig n m :=
  .pathMap (hom A x z) a (triangles A f g) d h

section
variable (u : Edge B Γ A x y f) (v : Edge B Γ A y z g)
  (i : Edge B Γ A x z a) (j : HasType B Γ d (hom₂ A f g a))
include u v i j

def triangleMapTyped (r : Edge B Γ A x z h) :
    HasType B Γ (triangleMap A x z f g a d h)
      ((Ty.path (hom A x z) a h).arrow (hom₂ A f g h)) := by
  rw [← triangles_inst]
  exact (triangleFamily u v).pathMap i.arrow (by rw [triangles_inst]; exact j) r.arrow

def triangleMapBeta :
    TmEq B Γ (.app (triangleMap A x z f g a d a) (.refl a)) d (hom₂ A f g a) := by
  rw [← triangles_inst]
  exact (triangleFamily u v).transportBeta i.arrow (by rw [triangles_inst]; exact j)

def triangleMapEquiv (s : Witness B Γ (isSegal A)) (r : Edge B Γ A x z h) :
    Witness B Γ ((Ty.path (hom A x z) a h).isEquiv (hom₂ A f g h)
      (triangleMap A x z f g a d h)) := by
  rw [← triangles_inst]
  exact Total.pathMapEquiv (specialize s u v) i.arrow (by rw [triangles_inst]; exact j) r.arrow

end

/-- Proposition 5.10, with (5.11) based at the second degeneracy. -/
def theorem510 (s : Witness B Γ (isSegal A)) (u : Edge B Γ A x y f) (v : Edge B Γ A x y g) :
    Witness B Γ ((Ty.path (hom A x y) f g).isEquiv (hom₂ A (identity x) f g)
      (triangleMap A x y (identity x) f f (secondDegeneracy f) g)) :=
  triangleMapEquiv (idEdge u.src) u u (rightTriangle u) s v

/-- Proposition 5.12, based at the chosen composition triangle. -/
def theorem512 (s : HasType B Γ c (isSegal A)) (u : Edge B Γ A x y f)
    (v : Edge B Γ A y z g) (r : Edge B Γ A x z h) :
    Witness B Γ ((Ty.path (hom A x z) (comp c x y z f g) h).isEquiv (hom₂ A f g h)
      (triangleMap A x z f g (comp c x y z f g) (cell c x y z f g) h)) :=
  triangleMapEquiv u v (composeEdge s u v) (composeCell s u v) s.witness r

/-- Extract a path and retain the comparison with the original triangle. -/
def readCell (s : HasType B Γ c (isSegal A)) (u : Edge B Γ A x y f)
    (v : Edge B Γ A y z g) (r : Edge B Γ A x z h) (p : HasType B Γ k (hom₂ A f g h)) :
    Σ q : Path B Γ (hom A x z) (comp c x y z f g) h,
      Path B Γ (hom₂ A f g h)
        (.app (triangleMap A x z f g (comp c x y z f g) (cell c x y z f g) h) q.term) k :=
  (theorem512 s u v r).preimage p

end RSTT.Simplicial.Segal
