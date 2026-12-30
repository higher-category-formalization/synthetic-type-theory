import TriangulatedModel.SimplexBits
import TriangulatedModel.SimplexLayer

/-!
# Reading an ordered tuple as a finite rank

The universal property includes an arbitrary base map and
a varying bound. At zero the simplex is the identity type of
the lower endpoint with itself.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Context.A2.Clipped
open RSTT.Triangulated.Simplicial


variable {X Y : Cubes.{u}} {n : ℕ}

structure Reads (n : ℕ) (b : X ⟶ interval) (A : Family X) where
  rank : A.total ⟶ chain n
  bound : Below (rank ≫ cut n) (A.projection ≫ b)
  unique : ∀ {Y : Cubes.{u}} {p q : Y ⟶ A.total},
    p ≫ rank = q ≫ rank → p ≫ A.projection = q ≫ A.projection → p = q
  existsAt : ∀ {Y : Cubes.{u}} (f : Y ⟶ X) (r : Y ⟶ chain n),
    Below (r ≫ cut n) (f ≫ b) →
    ∃ a : Y ⟶ A.total, a ≫ rank = r ∧ a ≫ A.projection = f

abbrev doneAt (X : Cubes.{u}) := Id (lo X) (lo X)

def nilRank (X : Cubes.{u}) : X ⟶ chain 0 :=
  lo X ≫ post (OrderHom.const _ 0)

theorem nilUnique (a b : X ⟶ chain 0) : a = b := by
  ext P d x
  apply ULift.ext
  apply OrderHom.ext
  funext z
  exact (show ∀ i j : Fin 1, i = j by decide) _ _

def emptyReads (b : X ⟶ interval) : Reads 0 b (doneAt X) where
  rank := nilRank _
  bound := by
    intro P d x z
    exact Fin.zero_le _
  unique := by
    intro Y p q _ e
    have : Mono (doneAt X).d.p := id_mono
    have : Mono (doneAt X).projection := (doneAt X).square.mono_snd_of_mono
    exact (cancel_mono _).mp e
  existsAt := by
    intro Y f r _
    exact ⟨f ≫ (doneAt X).graph (proof (lo X) (lo X) rfl),nilUnique _ _,
      by rw [Category.assoc,Family.graph_projection,Category.comp_id]⟩

theorem below_pre {a b : X ⟶ interval} (e : Below a b) (f : Y ⟶ X) :
    Below (f ≫ a) (f ≫ b) :=
  fun P d x => e P d ((f.app P).app d x)

variable (b : X ⟶ interval) {A : Family (first X)} (s : Reads n (topVar X) A)

abbrev successorRank := combine (leading b A) (tail b A ≫ s.rank)

theorem cut_rank : successorRank b s ≫ cut (n+1) = leading b A := by
  apply cut_combine
  rw [Category.assoc]
  exact below_pre s.bound _

theorem drop_rank : successorRank b s ≫ drop n = tail b A ≫ s.rank := by
  apply drop_combine
  rw [Category.assoc]
  exact below_pre s.bound _

theorem rank_unique {p q : Y ⟶ (layer b A).total}
    (e : p ≫ successorRank b s = q ≫ successorRank b s)
    (h : p ≫ (layer b A).projection = q ≫ (layer b A).projection) : p = q := by
  apply (cancel_mono (tail b A)).mp
  apply s.unique
  · rw [Category.assoc,Category.assoc,← drop_rank,← Category.assoc,
      ← Category.assoc,e]
  apply intervalPair
  · rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc]
    change p ≫ leading b A = q ≫ leading b A
    rw [← cut_rank b s,← Category.assoc,← Category.assoc,e]
  · rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc,over]
    exact h

theorem rank_exists (f : Y ⟶ X) (r : Y ⟶ chain (n+1))
    (h : Below (r ≫ cut _) (f ≫ b)) :
    ∃ a : Y ⟶ (layer b A).total,
      a ≫ successorRank b s = r ∧ a ≫ (layer b A).projection = f := by
  let g := occupied f (r ≫ cut _)
  have t : Below ((r ≫ drop n) ≫ cut n) (g ≫ topVar X) := by
    rw [Category.assoc,occupied_top]
    exact cut_drop _
  obtain ⟨z,rz,pz⟩ := s.existsAt g _ t
  have k : Below (z ≫ A.projection ≫ topVar X)
      (z ≫ A.projection ≫ (I X).projection ≫ b) := by
    rw [← Category.assoc z,← Category.assoc z,pz,occupied_top,occupied_base_assoc]
    exact h
  obtain ⟨a,w⟩ := (admits b A z).mpr k
  refine ⟨a,?_,?_⟩
  · apply Clipped.ext
    · rw [Category.assoc,cut_rank,leading,← Category.assoc,w,← Category.assoc,pz,occupied_top]
    · rw [Category.assoc,drop_rank,← Category.assoc,w,rz]
  · rw [← over,← Category.assoc,w,← Category.assoc,pz,occupied_base]

def nextReads : Reads (n+1) b (layer b A) where
  rank := successorRank b s
  bound := by rw [cut_rank];exact leading_below _ _
  unique := rank_unique b s
  existsAt := rank_exists b s

end Context.A2.Clipped
end RSTT.Triangulated
