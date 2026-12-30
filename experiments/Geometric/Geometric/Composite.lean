import Geometric.Interchanger
import Geometric.Vertical

/-!
# The two triangle witnesses identify the horizontal composite

Use strict uniqueness on powers to compare each half of the square
with the triangle chosen by horn filling. This applies before taking
components and with an arbitrary parameter. Only the target needs a
strict Segal inverse.
-/
namespace RSTT.Simplicial.Transfer.Geometric
open Double Families
universe u v w r s t

def edgeFace (A : Double) (p : Arrow 1 2) := base A (horizontal (coface p))

namespace Vertical
variable {A : Double.{u}} {B : Double.{v}} {V : Double.{w}}
  {F G H : Hom A B} (α : Directed F G) (β : Directed G H) (s : Inverse (rs55 B))

private theorem factors {m n : Nat} (z : rim.level m n) :
    z.val = e01.comp (early.comp z.val) ∨ z.val = e12.comp (late.comp z.val) := by
  obtain ⟨k,h,e⟩ := z.property
  rcases (show ∀ k : Fin 3, k ≠ 1 → k = 0 ∨ k = 2 by decide) k h with rfl|rfl
  · exact .inr (Arrow.ext fun i => (show ∀ j : Fin 3, j ≠ 0 → j = e12 (late j) by decide)
      _ (e i))
  · exact .inl (Arrow.ext fun i => (show ∀ j : Fin 3, j ≠ 2 → j = e01 (early j) by decide)
      _ (e i))

theorem unique (T : Hom (prod A (simplexAt 2)) B) (l : T.comp (edgeFace A e01) = α.run)
    (r : T.comp (edgeFace A e12) = β.run) : T = triangle α β s := by
  apply Strict.cancel (strict s)
  apply Hom.ext
  intro m n z
  change T.app (z.1,z.2.val) = (triangle α β s).app (z.1,z.2.val)
  rcases factors z.2 with h|h
  · rw [h]
    exact Hom.at (l.trans (left α β s).symm) (z.1,early.comp z.2.val)
  · rw [h]
    exact Hom.at (r.trans (right α β s).symm) (z.1,late.comp z.2.val)

theorem natural (f : Hom V A) :
    compose (α.pre f) (β.pre f) s = (compose α β s).pre f := by
  have h := unique (α.pre f) (β.pre f) s ((triangle α β s).comp (over f _))
    (Hom.ext fun z => Hom.at (left α β s) (f.app z.1,z.2))
    (Hom.ext fun z => Hom.at (right α β s) (f.app z.1,z.2))
  exact Directed.ext (congrArg (fun g => Hom.comp g (edgeFace V e02)) h.symm)

end Vertical

namespace Gray
variable {A : Double.{u}} {B : Double.{v}} {C : Double.{w}}
  {F G : Hom A B} {J K : Hom B C} (β : Directed J K) (α : Directed F G)
  (s : Inverse (rs55 C))

def wedge (A : Double) (a b : Arrow 2 1) :
    Hom (prod A (simplexAt 2)) (prod (prod A intervalObject) intervalObject) where
  app z := ((z.1,a.comp z.2),b.comp z.2)
  nat _ _ _ := rfl

def leg (A : Double) (a b : Arrow 1 1) :
    Hom (prod A intervalObject) (prod (prod A intervalObject) intervalObject) where
  app z := ((z.1,a.comp z.2),b.comp z.2)
  nat _ _ _ := rfl

theorem side {a b : Arrow 2 1} {c d : Arrow 1 1} (p : Arrow 1 2)
    (h : a.comp p = c) (k : b.comp p = d) :
    ((box β α).comp (wedge A a b)).comp (edgeFace A p) = (box β α).comp (leg A c d) := by
  subst c d
  rfl

theorem first_triangle :
    (box β α).comp (wedge A early late) =
      Vertical.triangle (α.post J) (β.pre G) s := by
  apply Vertical.unique
  · exact (side β α (a := early) (b := late) (c := .id 1) (d := constAt 0)
      e01 (Arrow.pair_ext rfl rfl) (Arrow.pair_ext rfl rfl)).trans (bottom β α)
  · exact (side β α (a := early) (b := late) (c := constAt 1) (d := .id 1)
      e12 (Arrow.pair_ext rfl rfl) (Arrow.pair_ext rfl rfl)).trans (right β α)

theorem second_triangle :
    (box β α).comp (wedge A late early) =
      Vertical.triangle (β.pre F) (α.post K) s := by
  apply Vertical.unique
  · exact (side β α (a := late) (b := early) (c := constAt 0) (d := .id 1)
      e01 (Arrow.pair_ext rfl rfl) (Arrow.pair_ext rfl rfl)).trans (left β α)
  · exact (side β α (a := late) (b := early) (c := .id 1) (d := constAt 1)
      e12 (Arrow.pair_ext rfl rfl) (Arrow.pair_ext rfl rfl)).trans (top β α)

theorem first :
    Vertical.compose (α.post J) (β.pre G) s = horizontal β α :=
  Directed.ext ((congrArg (fun g => Hom.comp g (edgeFace A e02)) (first_triangle β α s).symm).trans
    (side β α (a := early) (b := late) (c := .id 1) (d := .id 1)
      e02 (Arrow.pair_ext rfl rfl) (Arrow.pair_ext rfl rfl)))

theorem second :
    Vertical.compose (β.pre F) (α.post K) s = horizontal β α :=
  Directed.ext ((congrArg (fun g => Hom.comp g (edgeFace A e02)) (second_triangle β α s).symm).trans
    (side β α (a := late) (b := early) (c := .id 1) (d := .id 1)
      e02 (Arrow.pair_ext rfl rfl) (Arrow.pair_ext rfl rfl)))

theorem interchange :
    Vertical.compose (α.post J) (β.pre G) s = Vertical.compose (β.pre F) (α.post K) s :=
  (first β α s).trans (second β α s).symm

end Gray

namespace Nerves
variable {A : Cat.{u,v}} {B : Cat.{w,r}} {C : Cat.{s,t}}
  {F G : Hom A.object B.object} {J K : Hom B.object C.object}
  (β : Directed J K) (α : Directed F G)

/-- An independent proof using the ordinary component comparison. -/
theorem interchange :
    vcomp (α.post J) (β.pre G) = vcomp (β.pre F) (α.post K) := by
  apply component_ext
  intro x
  rw [component_vcomp, component_vcomp]
  exact gray β α x

end Nerves
end RSTT.Simplicial.Transfer.Geometric
