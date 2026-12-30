import SimplicialSound
import Geometric.AllHorns
import Geometric.Paths
import Foundation.RSTT.Simplicial.Functors.Functor

/-!
# Identifying the two retracts of RS 5.21

The syntax evaluator and the geometric construction have independent
definitions. Compare them first on all generalized points, then on
the dependent types of strict extensions.
-/
namespace RSTT.Simplicial.Transfer.Comparison521
open RSTT RSTT.Ordinary RSTT.Simplicial RSTT.Simplicial.Segal
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double RSTT.Simplicial.Families
universe u v w
variable {X : Double.{u}} {W : Double.{w}} {k : Split.Side} {b : Sound.Boundary k W X}

/-- The postcomposition formula interpreted with two independent
carriers has exactly the raw syntax used for both 6.1 actions. -/
theorem raw {n m : Nat} {I : Cube sig} (K : Shape I) (g t : Tm sig n m) :
    Tm.postDiagram K g t = Sound.Post.raw K g t := rfl

theorem cut (k : Split.Side) : Sound.cut k = Geometric.cut k :=
  Geometric.cut_unique k _ fun q => @Sound.cut_spec _ _ k q

theorem diagonal (k : Split.Side) : Sound.diagonal k = Geometric.diagonal k :=
  Geometric.diagonal_unique k _ fun q => @Sound.diagonal_spec _ _ k q

theorem rimCut (k : Split.Side) : Sound.rimCut k = Geometric.rimCut k :=
  Geometric.rimCut_unique k _ (by rw [← cut, Sound.cut_square])

theorem rimDiagonal (k : Split.Side) : Sound.rimDiagonal k = Geometric.rimDiagonal k :=
  Geometric.rimDiagonal_unique k _ (by rw [← diagonal, Sound.diagonal_square])

theorem hat (k : Split.Side) (b : Sound.Boundary k W X) : Sound.hat k b = Geometric.hat k b := by
  rw [Sound.hat_map, rimCut]
  rfl

/-- Keep the map and transport just the proof of its prescribed boundary. -/
def toGeometric (t : Sound.big k b) : Geometric.big k b :=
  ⟨t.map, (Diagrams.filling _ _).mpr ((Diagrams.asLift t).lies.trans (hat k b))⟩

def toSound (t : Geometric.big k b) : Sound.big k b :=
  ⟨t.map, (Diagrams.filling _ _).mpr ((Diagrams.asLift t).lies.trans (hat k b).symm)⟩

theorem roundTrip (t : Geometric.big k b) : toGeometric (toSound t) = t := rfl

theorem roundTrip' (t : Sound.big k b) : toSound (toGeometric t) = t := rfl

theorem up (t : Sound.small k b) : toGeometric (Sound.up t) = Geometric.up t := by
  apply Sec.ext
  change (Sound.up t).map = (Geometric.up t).map
  rw [Sound.up_map, Geometric.up_map, cut]

theorem down (t : Sound.big k b) : Sound.down t = Geometric.down (toGeometric t) := by
  apply Sec.ext
  rw [Sound.down_map, Geometric.down_map, diagonal]
  rfl

theorem mixed (t : Geometric.small k b) : Sound.down (toSound (Geometric.up t)) = t := by
  rw [down, roundTrip, Geometric.down_up]

/-- Compute the ordinary nerve filler using the interpreted projection
back to the small shape. The large filler is chosen geometrically. -/
theorem nerve (k : Split.Side) (C : Cat.{u,v}) (h : Sound.Boundary k W C.object) :
    Geometric.nerveFill C k.index (by cases k <;> decide) (by cases k <;> decide) h =
      Sound.down (k := k) (b := h) (toSound (Geometric.Strict.choose (i := k.inc)
        (Geometric.uniqueProduct k.index C.rs55Inverse) (Geometric.hat k h))) := by
  rw [down, roundTrip]
  exact Geometric.tetrahedron_at k C h

theorem post {Y : Double.{v}} (g : Hom W (Double.power X Y)) (t : Geometric.small k b) :
    (Sound.Post.fill g (Geometric.up t)).map =
      (Geometric.up (k := k) (h := Sound.Post.map g b) (Sound.Post.fill g t)).map := by
  erw [← up t, ← up (k := k) (b := Sound.Post.map g b) (Sound.Post.fill g t)]
  exact Sound.Post.up_map g t

/-- On directed diagrams the action by a fixed parameter is ordinary
postcomposition, including the two specified endpoints. -/
theorem postDirected {Y : Double.{v}} {F G : Hom W X}
    (a : Geometric.Directed F G) (r : Hom X Y) :
    (Sound.Post.fill (curry (r.comp (snd W X))) a.term).map = (a.post r).term.map :=
  (Sound.Post.fixed r a.term.map).trans (Geometric.Directed.post_term a r).symm

end RSTT.Simplicial.Transfer.Comparison521
