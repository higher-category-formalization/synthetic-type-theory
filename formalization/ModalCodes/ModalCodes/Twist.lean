import ModalSpaces.Opposite
import LeanFormalizations.Quasicategories.TwistedArrow

/-!
# Context action of the twist and opposite

The twist used here has variance (op, id). HCFP uses (id, op) on the
quasicategory side. Precompose their ordinal sum functor by reversal.
-/
namespace RSTT.Simplicial.DirectedUniverse.Modal.OpenCodes
open Transfer Transfer.Double Transfer.Reedy
open RSTT.Simplicial.DirectedUniverse.Modal.Opposite
universe u v w
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

namespace Geometry
open LeanFormalizations.Quasicategories
open scoped _root_.Simplicial CategoryTheory

abbrev dim (n : Nat) := n+n+1
variable {k m n : Nat}

def Q (a : Transfer.Arrow m n) : Transfer.Arrow (dim m) (dim n) :=
  read (twistedArrowOrdinal.map (write (rev a)))

theorem Q_id (n : Nat) : Q (.id n) = .id (dim n) := by
  rw [Q, rev_id]
  exact congrArg read (twistedArrowOrdinal.map_id ⦋n⦌)

theorem Q_comp (a : Transfer.Arrow m n) (b : Transfer.Arrow k m) :
    Q (a.comp b) = (Q a).comp (Q b) := by
  rw [Q, ← rev_comp]
  exact congrArg read (twistedArrowOrdinal.map_comp (write (rev b)) (write (rev a)))

def l (n : Nat) : Transfer.Arrow n (dim n) :=
  read (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋n⦌)

def r (n : Nat) : Transfer.Arrow n (dim n) :=
  read (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋n⦌)

theorem Q_l (a : Transfer.Arrow m n) : (Q a).comp (l m) = (l n).comp (rev a) := by
  open AugmentedSimplexCategory in
    exact congrArg (fun h : ⦋m⦌ ⟶ ⦋dim n⦌ => read h)
      (inl_comp_tensorHom (x₁ := .of ⦋m⦌) (x₂ := .of ⦋m⦌)
        (y₁ := .of ⦋n⦌) (y₂ := .of ⦋n⦌)
        (write (rev a)) (SimplexCategory.rev.map (write (rev a))))

theorem Q_r (a : Transfer.Arrow m n) : (Q a).comp (r m) = (r n).comp a := by
  refine Eq.trans (b := (r n).comp (rev (rev a))) ?_ (congrArg (r n).comp (twice a))
  open AugmentedSimplexCategory in
    exact congrArg (fun h : ⦋m⦌ ⟶ ⦋dim n⦌ => read h)
      (inr_comp_tensorHom (x₁ := .of ⦋m⦌) (x₂ := .of ⦋m⦌)
        (y₁ := .of ⦋n⦌) (y₂ := .of ⦋n⦌)
        (write (rev a)) (SimplexCategory.rev.map (write (rev a))))

private theorem l_val (i : Fin (n+1)) : (l n i).val = i.val :=
  congrArg Fin.val (AugmentedSimplexCategory.inl'_eval ⦋n⦌ ⦋n⦌ i)

private theorem r_val (i : Fin (n+1)) : (r n i).val = n+1+i.val :=
  congrArg Fin.val (AugmentedSimplexCategory.inr'_eval ⦋n⦌ ⦋n⦌ i)

theorem rev_l (n : Nat) : rev (l n) = r n := by
  apply Transfer.Arrow.ext
  intro i
  apply Fin.ext
  change ((l n i.rev).rev).val = _
  rw [Fin.val_rev, l_val, r_val, Fin.val_rev]
  unfold dim
  omega

theorem rev_r (n : Nat) : rev (r n) = l n := by
  rw [← rev_l, twice]

theorem cover (i : Fin (dim n + 1)) :
    (∃ j, l n j = i) ∨ (∃ j, r n j = i) := by
  unfold dim at i
  by_cases h : i.val ≤ n
  · exact .inl ⟨⟨i.val,Nat.lt_succ_of_le h⟩, Fin.ext (l_val ⟨i.val,Nat.lt_succ_of_le h⟩)⟩
  · refine .inr ⟨⟨i.val - (n+1),by omega⟩, Fin.ext ?_⟩
    rw [r_val]
    dsimp
    omega

theorem rev_Q (a : Transfer.Arrow m n) : rev (Q a) = Q a := by
  have hl : (rev (Q a)).comp (l m) = (Q a).comp (l m) := by
    rw [← rev_r, rev_comp, Q_r, ← rev_comp, rev_r, rev_r, Q_l]
  have hr : (rev (Q a)).comp (r m) = (Q a).comp (r m) := by
    rw [← rev_l, rev_comp, Q_l, ← rev_comp, rev_l, twice, rev_l, Q_r]
  apply Transfer.Arrow.ext
  intro i
  obtain ⟨j,rfl⟩ | ⟨j,rfl⟩ := cover i
  · exact congrArg (fun z : Transfer.Arrow m (dim n) => z j) hl
  · exact congrArg (fun z : Transfer.Arrow m (dim n) => z j) hr

def tw (X : Double.{u}) : Double.{u} where
  level m n := X.level (dim m) n
  pull a b := X.pull (Q a) b
  id z := by rw [Q_id, X.id]
  comp a b c d z := by rw [X.comp, Q_comp]

variable {X : Double.{u}} {Y : Double.{v}}

def act (g : Hom X Y) : Hom (tw X) (tw Y) :=
  ⟨g.app, fun i j => g.nat (Q i) j⟩

def π₀ (X : Double.{u}) : Hom (tw X) (op X) where
  app {m n} := X.pull (l m) (.id n)
  nat := by
    intro k j m n a b z
    change X.pull (l k) _ (X.pull (Q a) b z) = X.pull (rev a) b (X.pull (l m) _ z)
    rw [X.comp, X.comp, Q_l]
    rfl

def π₁ (X : Double.{u}) : Hom (tw X) X where
  app {m n} := X.pull (r m) (.id n)
  nat := by
    intro k j m n a b z
    change X.pull (r k) _ (X.pull (Q a) b z) = X.pull a b (X.pull (r m) _ z)
    rw [X.comp, X.comp, Q_r]
    rfl

def swap (X : Double.{u}) : Double.Equiv (tw X) (tw (op X)) where
  hom := ⟨fun z => z, by
    intro k j m n a b z
    change X.pull (Q a) b z = X.pull (rev (Q a)) b z
    rw [rev_Q]⟩
  inv := ⟨fun z => z, by
    intro k j m n a b z
    change X.pull (rev (Q a)) b z = X.pull (Q a) b z
    rw [rev_Q]⟩
  left _ := rfl
  right _ := rfl

theorem swap_natural (g : Hom X Y) :
    (swap Y).hom.comp (act g) = (act (flip g)).comp (swap X).hom := rfl

theorem swap_target (X : Double.{u}) :
    (π₁ (op X)).comp (swap X).hom = π₀ X := by
  apply Hom.ext
  intro m n z
  change X.pull (rev (r m)) (.id n) z = _
  rw [rev_r]
  rfl

theorem swap_source (X : Double.{u}) :
    (π₀ (op X)).comp (swap X).hom = turn (flip (π₁ X)) := by
  apply Hom.ext
  intro m n z
  change X.pull (rev (l m)) (.id n) z = _
  rw [rev_l]
  rfl

end Geometry

end
end RSTT.Simplicial.DirectedUniverse.Modal.OpenCodes
