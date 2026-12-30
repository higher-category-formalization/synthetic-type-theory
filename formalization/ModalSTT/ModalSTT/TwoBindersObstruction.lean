import ModalSTT.NoInverse
import ModalSTT.TwoBinders

/-!
The inverse in the geometric model cannot be eliminated as an
abbreviation in the original explicit-substitution theory.
-/
namespace RSTT.ModalSTT.TwoBinders

theorem noComparison {th : ModalTheory} (h : ∀ j, th j → NoInverse.Valid j)
    {g a x s : Raw} : ¬ Comparison th g a x s := by
  intro c
  exact NoInverse.obstruct h _ _ _ _ _ _ _ _ _ c.combine_separate

/-- A closed typed triple witnessing the failure of admissibility. -/
theorem closed_obstruction :
    let th : ModalTheory := fun _ => False
    let g := Raw.empty
    let a := Raw.one g
    let x := Raw.star g
    Derives th (.c g) ∧ Derives th (.t g a) ∧ Derives th (.m g a x) ∧
      Derives th (.s (context g a x) (.based g a x) (combine g a x)) ∧
      ¬ ∃ s, Comparison th g a x s := by
  exact ⟨.empty,.one .empty,.star .empty,combine_typed .empty (.one .empty) (.star .empty),
    fun ⟨_, h⟩ => noComparison (fun _ => False.elim) h⟩

end RSTT.ModalSTT.TwoBinders
