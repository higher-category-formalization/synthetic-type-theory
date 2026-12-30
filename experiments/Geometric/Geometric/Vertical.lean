import Geometric.Transformations

/-!
# Vertical composition by the chosen 2-horn filler (RS 6.5)

The two maps on the horn overlap along the common endpoint. The strict
inverse on the target supplies a triangle over the whole parameter A.
Evaluating its three edges at an object recovers the ordinary composite.
-/
namespace RSTT.Simplicial.Transfer.Geometric
open Double Families
universe u v w r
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

namespace Nerves
variable {C : Cat.{u,v}} {D : Cat.{w,r}} {F G H : Hom C.object D.object}
  (α : Directed F G) (β : Directed G H)

def vcomp : Directed F H := Vertical.compose α β D.rs55Inverse

theorem component_id (F : Hom C.object D.object) (x : C.Obj) :
    component (Directed.refl F) x = D.id (mapObj F x) :=
  (readMor F (n := 0) ((vertex C x).app (n := 0) (.id 1)) 0 1 (by decide)).symm.trans
    (map_id F x)

def atTriangle (x : C.Obj) : D.String 2 :=
  (Vertical.triangle α β D.rs55Inverse).app (n := 0)
    ((node C x).pull (constAt 0),Arrow.id 2)

theorem atTriangle_side (x : C.Obj) {i j : Fin 3} (p : i ≤ j) :
    ((Vertical.side α β D.rs55Inverse (.two p)).app (n := 0)
      ((node C x).pull (constAt 0),Arrow.id 1)).mor 0 1 (by decide) =
      (atTriangle α β x).mor i j p :=
  congrArg (fun y : D.String 1 => y.mor 0 1 (by decide))
    ((Vertical.triangle α β D.rs55Inverse).nat (.two p) (.id 0)
      ((node C x).pull (constAt 0),Arrow.id 2))

theorem component_vcomp (x : C.Obj) :
    component (vcomp α β) x = D.seq (component α x) (component β x) := by
  have l := atTriangle_side α β x (show (0 : Fin 3) ≤ 1 by decide)
  have r := atTriangle_side α β x (show (1 : Fin 3) ≤ 2 by decide)
  rw [Vertical.left] at l
  rw [Vertical.right] at r
  exact (atTriangle_side α β x (show (0 : Fin 3) ≤ 2 by decide)).trans
    (((atTriangle α β x).seq 0 1 2 _ _).symm.trans (by rw [← l,← r]; rfl))

end Nerves
end RSTT.Simplicial.Transfer.Geometric
