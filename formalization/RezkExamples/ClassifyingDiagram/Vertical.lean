import ClassifyingDiagram.FinStar

/-!
# A nondegenerate loop of the complete Segal space

The transposition of the two non-basepoints acts on the same underlying
set in the horizontal and vertical directions.
-/
namespace RSTT.ClassifyingDiagram
open CategoryTheory Opposite LeanFormalizations.CompleteSegalSpaces
open scoped _root_.Simplicial MonoidalCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
namespace Pointed
open RSTT.Simplicial.Transfer.FinStar

def coordinate (r : Fin 2) : Based 2 2 := if r = 0 then .id 2 else swap

theorem coordinate_twice (r : Fin 2) :
    (coordinate r).seq (coordinate r) = .id 2 := by
  unfold coordinate
  split
  · rfl
  · exact swap_swap

def loop : G 0 1 where
  obj _ := ⟨2⟩
  map p q _ := (coordinate p.2).seq (coordinate q.2)
  unit p := coordinate_twice _
  mul p q r _ _ := by
    change ((coordinate p.2).seq (coordinate q.2)).seq ((coordinate q.2).seq (coordinate r.2)) = _
    rw [Based.assoc, ← Based.assoc (coordinate q.2), coordinate_twice, Based.left]

def loopCell : Cell Size 0 1 := (grids Size 0 1).symm loop

theorem loop_action (x : V 2) :
    change one (load loop x) (𝟙 ⦋0⦌) atEnd =
      load (point 2) ((ModalFin.Examples.loop.map (0,0) (0,1) (Fin.le_refl _)).val x) := by
  rw [load_change,Bridge.loop_transport,move_eq]
  have p : Apex.pull loop (ord (𝟙 ⦋0⦌)) (ord atEnd) = point 2 := by
    apply ModalFin.Cat.Grid.ext
    · intro; rfl
    · intro a b h
      exact heq_of_eq swap_swap
  apply (coordinates 0 0).injective
  rw [coordinates_load,coordinates_load]
  exact Sigma.ext p (heq_of_eq (rfl : swap.act x = swap.act x))

theorem loop_horizontal (x : V 2) :
    change one (load loop x) (𝟙 ⦋0⦌) atEnd =
      change one (load (edge swap) x) atEnd (𝟙 ⦋0⦌) := by
  rw [loop_action,Bridge.loop_transport,endpoint]

theorem loop_moves :
    change one (load loop 1) (𝟙 ⦋0⦌) atEnd ≠ load (point 2) 1 := by
  rw [loop_action,ModalFin.Examples.swap_action]
  intro h
  have p := congrArg (coordinates 0 0) h
  rw [coordinates_load,coordinates_load] at p
  exact (show (2 : V 2) ≠ 1 by decide) (eq_of_heq (Sigma.mk.inj p).2)

theorem nondegenerate (s : Cell Size 0 0) :
    loopCell ≠ ((diagram Size).obj (op ⦋0⦌)).map
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op s := by
  intro h
  have p := congrArg (grids Size 0 1) h
  rw [grids_v,loopCell,Equiv.apply_symm_apply] at p
  let D := grids Size 0 0 s
  have t : ∀ E : G 0 1,
      E = D.pull (ModalFin.Stage.Arr.mk (i := ⟨0,1⟩) (.id 0) (.const 0)) →
      ∀ x : Elem (E.obj (0,0)), ∀ e : E.obj (0,0) = E.obj (0,1),
      (arrow E (0,1)).act x = cast (congrArg Elem e) x := by
    rintro _ rfl x e
    change (show Based _ _ from D.map (0,0) (0,0) _).act x = _
    rw [D.unit]
    rfl
  exact (show (2 : V 2) ≠ 1 by decide) (t loop p 1 rfl)

end Pointed

end
end RSTT.ClassifyingDiagram
