import Diagrams.Start

/-! A strict presheaf obstruction to a right adjoint of interval power
on simplicial spaces. The square and the separating test are vertically
discrete. Only naturality at horizontal simplices is needed. -/
namespace RSTT.Simplicial.SpaceFamilies.NotTiny
open Transfer Transfer.Double Transfer.Geometric Families
universe u
noncomputable section

abbrev I := intervalObject
abbrev square := prod I I

/-- A predicate on horizontal edges, without compatibility restrictions. -/
def flags : Double where
  level m _ := Arrow 1 m → Prop
  pull i _ f d := f (i.comp d)
  id _ := rfl
  comp _ _ _ _ _ := rfl

def empty : Hom (Double.power I square) flags where
  app _ _ := False
  nat _ _ _ := rfl

def sample {m n : Nat} (f : (Double.power I square).level m n)
    (i : Arrow 1 m) (v : Fin 2) : square.level 1 n :=
  f.app ((i,.id n),constAt v)

theorem sample_pull {k l m n : Nat} (i : Arrow k m) (j : Arrow l n)
    (f : (Double.power I square).level m n) (a : Arrow 1 k) (v : Fin 2) :
    sample ((Double.power I square).pull i j f) a v = sample f (i.comp a) v :=
  f.nat (.id 1) j ((i.comp a,.id n),constAt v)

/-- Detect maps hitting both incomparable corners, in the specified order. -/
def separates : Hom (Double.power I square) flags where
  app f i := (sample f i 0).1.fn 1 = 1 ∧ (sample f i 0).2.fn 1 = 0 ∧
    (sample f i 1).1.fn 0 = 0 ∧ (sample f i 1).2.fn 0 = 1
  nat i j f := by
    funext a
    rw [sample_pull,sample_pull]
    rfl

def probe {m n : Nat} (q : square.level m n) : Hom (simplexAt m) square where
  app i := (q.1.comp i, q.2.comp i)
  nat _ _ _ := rfl

/-- The image of a single chain cannot contain both corners. -/
theorem same_on_chains {m n : Nat} (q : square.level m n) :
    separates.comp (postAt I (probe q)) = empty.comp (postAt I (probe q)) := by
  apply Hom.ext
  intro k l z
  funext i
  apply propext
  refine ⟨?_,False.elim⟩
  let a := (z.app ((i,.id l),constAt 0)).fn 1
  let b := (z.app ((i,.id l),constAt 1)).fn 0
  change q.1.fn a = 1 ∧ q.2.fn a = 0 ∧ q.1.fn b = 0 ∧ q.2.fn b = 1 → False
  rintro ⟨h₁,h₂,h₃,h₄⟩
  rcases Fin.le_total a b with d|d
  · have e := q.1.mono d
    rw [h₁,h₃] at e
    exact (show ¬(1 : Fin 2) ≤ 0 by decide) e
  · have e := q.2.mono d
    rw [h₄,h₂] at e
    exact (show ¬(1 : Fin 2) ≤ 0 by decide) e

def identitySquare : (Double.power I square).level 1 0 where
  app z := (z.1.1,z.2)
  nat _ _ _ := rfl

theorem different : separates ≠ empty := by
  intro e
  have h : separates.app identitySquare (.id 1) := ⟨rfl,rfl,rfl,rfl⟩
  rw [e] at h
  exact h

/-- Even a natural injection at the square is impossible. The target R
may be in a larger universe. -/
theorem no_transpose (R : Double.{u})
    (transpose : ∀ X : Double.{0}, Hom (Double.power I X) flags → Hom X R)
    (nat : ∀ {m} (i : Hom (simplexAt m) square) (f : Hom (Double.power I square) flags),
      transpose (simplexAt m) (f.comp (postAt I i)) = (transpose square f).comp i) :
    ¬ Function.Injective (transpose square) := by
  intro inj
  apply different
  apply inj
  apply Hom.ext
  intro m n z
  have e := (nat (probe z) separates).symm.trans
    ((congrArg (transpose (simplexAt m)) (same_on_chains z)).trans (nat (probe z) empty))
  exact Hom.at e (m := m) (n := n) (.id m)

end
end RSTT.Simplicial.SpaceFamilies.NotTiny
