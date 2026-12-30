import Weighted.Cells

/-!
# From inner horns to the generators in A.23(2)

Attach cells a row at a time, including m = 0. The induction is uniform
in the vertical boundary. The conclusion is a statement about the right
lifting tests, independent of any classification of trivial fibrations.
-/
namespace RSTT.Simplicial.Transfer.Weighted
open Double
universe u

namespace Grid
variable {m a b : Nat} {X : Double.{u}}

theorem begin_stage (m : Nat) (X : Double.{u}) :
    Reach (initial m) (stage m 0) X := by
  refine narrow (start _ _) (fun _ t => .inl t) ?_
  intro k z h
  rcases h with t|t
  · exact t
  · refine .inr ⟨0,by decide,fun i e => ?_⟩
    exact Nat.not_lt_zero _ (t i (congrArg Fin.val e))

theorem first_cut (h : Reach (initial m) (stage m a) X) :
    Reach (initial m) (cut m a (m+1)) X := by
  refine narrow h (fun _ t => .inl (.inl t)) ?_
  intro k z w
  rcases w with t|⟨_,l⟩
  · exact t
  · refine .inl (.inr ⟨2,by decide,fun i e => ?_⟩)
    have p := l i (congrArg Fin.val e)
    omega

theorem step (h : HornTest X) (ab : a ≤ b) (bm : b ≤ m)
    (t : Reach (initial m) (cut m a (b+1)) X) :
    Reach (initial m) (cut m a b) X := by
  have u : Reach (initial m) (halfway m a b) X := by
    by_cases p : a < b
    · let r : Index m := ⟨a,b,0,ab,bm,by decide,p⟩
      exact r.cell.attach h t
    · refine narrow t (fun _ g => .inl (.inl (.inl g))) ?_
      intro k z g
      exact Or.resolve_right g (fun e => p e.1)
  let r : Index m := ⟨a,b,1,ab,bm,by decide,by omega⟩
  exact r.cell.attach h u

theorem final_cut (h : HornTest X) (am : a ≤ m)
    (t : Reach (initial m) (stage m a) X) :
    Reach (initial m) (cut m a a) X := by
  have aux (i b : Nat) (e : b+i=m+1) (l : a ≤ b) :
      Reach (initial m) (cut m a b) X := by
    induction i generalizing b with
    | zero =>
      have k : b = m+1 := by omega
      rw [k]
      exact first_cut t
    | succ i ih =>
      exact step h l (by omega) (ih (b+1) (by omega) (by omega))
  exact aux (m+1-a) a (by omega) (Nat.le_refl _)

theorem all_stages (h : HornTest X) (l : a ≤ m+1) :
    Reach (initial m) (stage m a) X := by
  induction a with
  | zero => exact begin_stage _ _
  | succ a ih =>
    refine narrow (final_cut h (by omega : a ≤ m) (ih (by omega))) (fun _ p => .inl p) ?_
    intro k z e
    rcases e with w|w
    · exact .inl (.inl w)
    · letI := decStage a (m := m) z
      by_cases t : (stage m a).test z
      · exact .inl t
      obtain ⟨i,p,q⟩ := bottom w (fun v => t (.inr v))
      refine .inr ⟨w,?_⟩
      intro j d
      rw [← p]
      exact row _ (by omega)

end Grid

theorem horns_to_generators {X : Double.{u}} (h : HornTest X) (m : Nat) :
    BoundaryTest (restriction (generator m) X) := by
  apply finish (Grid.all_stages h (Nat.le_refl (m+1)))
  intro k z
  exact .inr (fun i _ => (z.1.fn i).isLt)

theorem a23_tests (X : Double.{u}) :
    HornTest X ↔ ∀ m, BoundaryTest (restriction (generator m) X) :=
  ⟨horns_to_generators, generators_to_horns⟩

/-- The lifting-property formulation of A.21. -/
theorem a21_tests (X : Double.{u}) :
    HornTest X ↔ RectangleTest (Double.a22 X) :=
  (a23_tests X).trans (a22 X).symm

theorem rs55_tests (X : Double.{u}) :
    HornTest X ↔ RectangleTest (Double.rs55 X) :=
  (a21_tests X).trans (restriction_test X).symm

end RSTT.Simplicial.Transfer.Weighted
