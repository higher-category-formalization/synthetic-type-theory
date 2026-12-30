import FamilyTransfer.Geometry.Paths
import Simplicial.Comparison

/-!
# Vertical composition by the chosen 2-horn filler (RS 6.5)

The two maps on the horn overlap along the common endpoint. The strict
inverse on the target supplies a triangle over the whole parameter A.
Cutting a square into two triangles will use uniqueness of this filler.
-/
namespace RSTT.Simplicial.Transfer.Geometric
open Double Families
universe u v w x
namespace Strict

variable {K : Double.{u}} {L : Double.{v}} {X : Double.{w}} {W : Double.{x}}
  {i : Hom K L} (r : Inverse (restrict i X))

def fill (f : Hom (prod W K) X) : Hom (prod W L) X :=
  uncurry (r.inv.comp (curry f))

theorem computes (f : Hom (prod W K) X) :
    (fill r f).comp (tensor (.id W) i) = f := by
  have h : (restrict i X).comp (r.inv.comp (curry f)) = curry f :=
    Hom.ext fun z => Hom.at r.right ((curry f).app z)
  exact (congrArg uncurry h).trans (uncurry_curry _)

theorem unique (f : Hom (prod W L) X) :
    fill r (f.comp (tensor (.id W) i)) = f := by
  have h : r.inv.comp ((restrict i X).comp (curry f)) = curry f :=
    Hom.ext fun z => Hom.at r.left ((curry f).app z)
  exact (congrArg uncurry h).trans (uncurry_curry _)

include r in
theorem cancel {f g : Hom (prod W L) X}
    (e : f.comp (tensor (.id W) i) = g.comp (tensor (.id W) i)) : f = g :=
  (unique r f).symm.trans ((congrArg (fill r) e).trans (unique r g))

end Strict

def early : Arrow 2 1 where
  fn i := if i.val = 0 then 0 else 1
  mono := by
    intro i j h
    split <;> split <;> first | decide | omega

def late : Arrow 2 1 where
  fn i := if i.val = 2 then 1 else 0
  mono := by
    intro i j h
    split <;> split <;> first | decide | omega

namespace Vertical
variable {A : Double.{u}} {B : Double.{v}} {F G H : Hom A B}
  (α : Directed F G) (β : Directed G H) {m n : Nat}

abbrev rim := horiz innerHorn
abbrev incl := horizontal innerIncl

/-- The left edge is 01, and the right edge is 12. -/
def join (x : A.level m n) (h : rim.level m n) : B.level m n :=
  if h.val (Fin.last m) = 2 then β.run.app (x,late.comp h.val)
  else α.run.app (x,early.comp h.val)

theorem on_left (x : A.level m n) (h : rim.level m n) (l : ∀ i, h.val i ≠ 2) :
    join α β x h = α.run.app (x,early.comp h.val) := ite_eq_right (l _)

theorem on_right (x : A.level m n) (h : rim.level m n) (l : ∀ i, h.val i ≠ 0) :
    join α β x h = β.run.app (x,late.comp h.val) := by
  unfold join
  split
  · rfl
  next e =>
    have t : h.val = constAt 1 := by
      apply Arrow.ext
      intro i
      have lo := l i
      have hi := h.val.mono (Fin.le_last i)
      change h.val i = 1
      exact (show ∀ a b : Fin 3, a ≠ 0 → a ≤ b → b ≠ 2 → a = 1 by decide) _ _ lo hi e
    rw [t]
    exact (Hom.at α.tgt x).trans (Hom.at β.src x).symm

def glue : Hom (prod A rim) B where
  app z := join α β z.1 z.2
  nat a b z := by
    obtain ⟨k,p,h⟩ := z.2.property
    have e : k = 0 ∨ k = 2 :=
      (show ∀ k : Fin 3, k ≠ 1 → k = 0 ∨ k = 2 by decide) k p
    change join α β (A.pull a b z.1) (rim.pull a b z.2) = B.pull a b (join α β z.1 z.2)
    rcases e with rfl|rfl
    · rw [on_right _ _ _ _ (fun i => h (a i)), on_right _ _ _ _ h]
      exact β.run.nat a b (z.1,late.comp z.2.val)
    · rw [on_left _ _ _ _ (fun i => h (a i)), on_left _ _ _ _ h]
      exact α.run.nat a b (z.1,early.comp z.2.val)

variable (s : Inverse (rs55 B))

def strict : Inverse (restrict incl B) :=
  (restrictionSquare (liftSquare hornSquare) B).transfer s

def triangle : Hom (prod A (simplexAt 2)) B :=
  Strict.fill (strict s) (glue α β)

def side (p : Arrow 1 2) : Hom (prod A intervalObject) B :=
  (triangle α β s).comp (base A (horizontal (coface p)))

private theorem left_avoids (a : Arrow m 1) (i : Fin (m+1)) : (e01.comp a) i ≠ 2 := by
  simp only [e01, Arrow.comp, Arrow.two]
  split <;> decide

private theorem right_avoids (a : Arrow m 1) (i : Fin (m+1)) : (e12.comp a) i ≠ 0 := by
  simp only [e12, Arrow.comp, Arrow.two]
  split <;> decide

theorem left : side α β s e01 = α.run := by
  apply Hom.ext
  intro m n z
  let h : rim.level m n := ⟨e01.comp z.2, 2, by decide, left_avoids z.2⟩
  have e : early.comp e01 = .id 1 := Arrow.pair_ext rfl rfl
  have t : early.comp h.val = z.2 := congrArg (fun a : Arrow 1 1 => a.comp z.2) e
  exact (Hom.at (Strict.computes (strict s) (glue α β)) (z.1,h)).trans
    ((on_left α β z.1 h (left_avoids z.2)).trans (congrArg α.run.app (Prod.ext rfl t)))

theorem right : side α β s e12 = β.run := by
  apply Hom.ext
  intro m n z
  let h : rim.level m n := ⟨e12.comp z.2, 0, by decide, right_avoids z.2⟩
  have e : late.comp e12 = .id 1 := Arrow.pair_ext rfl rfl
  have t : late.comp h.val = z.2 := congrArg (fun a : Arrow 1 1 => a.comp z.2) e
  exact (Hom.at (Strict.computes (strict s) (glue α β)) (z.1,h)).trans
    ((on_right α β z.1 h (right_avoids z.2)).trans (congrArg β.run.app (Prod.ext rfl t)))

def compose : Directed F H where
  run := side α β s e02
  src := (congrArg (fun z => Hom.comp z (pinAt A 0)) (left α β s)).trans α.src
  tgt := (congrArg (fun z => Hom.comp z (pinAt A 1)) (right α β s)).trans β.tgt

end Vertical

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
def wedge (A : Double) (a b : Arrow 2 1) :
    Hom (prod A (simplexAt 2)) (prod (prod A intervalObject) intervalObject) where
  app z := ((z.1,a.comp z.2),b.comp z.2)
  nat _ _ _ := rfl

def leg (A : Double) (a b : Arrow 1 1) :
    Hom (prod A intervalObject) (prod (prod A intervalObject) intervalObject) where
  app z := ((z.1,a.comp z.2),b.comp z.2)
  nat _ _ _ := rfl

end Gray
end RSTT.Simplicial.Transfer.Geometric
