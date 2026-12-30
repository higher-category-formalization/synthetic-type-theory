import TriangulatedModel.SmallExtension
import TriangulatedModel.Realignment

/-!
# Fibrancy of the cubical classifier

For a small lifting problem, decode the given code over its source
and extend the family in the fiber universe. Relative classification
extends the code strictly, including the specified map of total spaces.
The small lifting criterion passes to arbitrary acyclic cofibrations.
-/
open CategoryTheory Limits
open TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section

namespace RSTT.Triangulated.Universe
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
attribute [local instance] kanQuillenModelCategory

theorem extend_code {A B : Cubes.{u+1}} (i : A ⟶ B) (hi : trivialCofibrations Cubes i)
    (hA : CellSmall A) (hB : CellSmall B) (c : A ⟶ U.{u}) :
    ∃ b : B ⟶ U.{u}, i ≫ b = c := by
  let p := pullback.snd generic c
  let s : IsPullback (pullback.fst generic c) p generic c :=
    IsPullback.of_hasPullback _ _
  obtain ⟨hs,hp⟩ := (recognized p).mp ⟨c,_,s⟩
  obtain ⟨Q,q,k,t,hq,hQ⟩ := small_extend i p hi (cells_of_small p hs hA) hA hB
  have := (cof_iff i).mp ((mem_trivialCofibrations_iff _).mp hi).1
  obtain ⟨b,_,_,e,_⟩ := relative t.flip s (small_of_cells q hQ)
  exact ⟨b,e⟩

theorem fibrant : IsFibrant U.{u} := by
  apply fibration_of_small_tests.{u+1,u} (terminal.from U)
  intro A B i hA hB hi
  constructor
  intro c _ _
  obtain ⟨b,e⟩ := extend_code i hi hA hB c
  exact ⟨⟨{ l := b,fac_left := e,fac_right := terminalIsTerminal.hom_ext _ _ }⟩⟩

theorem total_fibrant : IsFibrant Total.{u} := by
  have := fibrant.{u}
  have := fibration.{u}
  exact isFibrant_of_fibration generic

end RSTT.Triangulated.Universe
