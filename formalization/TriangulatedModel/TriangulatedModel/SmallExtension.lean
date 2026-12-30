import TriangulatedModel.SmallReduction

/-!
# Small fibration and equivalence extension

Apply the shared UniverseExtension theorems at the universe of the
fibers and transport back. This controls the size of the total spaces
without making any assumption on the size of a factorization chosen
in the larger model structure.
-/
open CategoryTheory Limits Opposite
open TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section

namespace RSTT.Triangulated.Universe
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
attribute [local instance] kanQuillenModelCategory

variable {P A B E V : Cubes.{u+1}}

theorem small_of_cells (p : E ⟶ B) (hE : CellSmall E) : IsSmall p := by
  intro j y
  have : Small.{u} ((raw.obj E).obj j) := hE j.1 j.2
  exact small_of_injective (f := fun x : Fiber (raw.map p) y => x.val) Subtype.val_injective

theorem cells_of_small (p : E ⟶ B) (hs : IsSmall p) (hB : CellSmall B) : CellSmall E := by
  intro j d
  let I : Site := (j,d)
  have : Small.{u} ((raw.obj B).obj I) := hB j d
  have : ∀ y : (raw.obj B).obj I, Small.{u} (Fiber (raw.map p) y) := hs I
  let present : (raw.obj E).obj I → Σ y : (raw.obj B).obj I, Fiber (raw.map p) y :=
    fun z => ⟨_,z,rfl⟩
  apply small_of_injective (f := present)
  intro x y h
  exact congrArg (fun z : Σ y : (raw.obj B).obj I, Fiber (raw.map p) y => z.2.val) h

theorem small_extend (i : A ⟶ B) (p : P ⟶ A) [Fibration p]
    (hi : trivialCofibrations Cubes i) (hP : CellSmall P) (hA : CellSmall A)
    (hB : CellSmall B) :
    ∃ (Q : Cubes.{u+1}) (q : Q ⟶ B) (k : P ⟶ Q),
      IsPullback p k i q ∧ Fibration q ∧ CellSmall Q := by
  let x := reduce hP
  let s := reduce hA
  let t := reduce hB
  obtain ⟨c,w⟩ := (mem_trivialCofibrations_iff _).mp hi
  have := (cof_iff i).mp c
  have := (cof_iff _).mpr (s.mono t i)
  have := s.weak t i
  have := x.fib s p
  obtain ⟨Q,q,k,sq,hq⟩ := Simplicial.UniverseExtension.extend cubicalCofibrations
    cubicalProper (fun _ _ _ _ => inferInstance) (s.down t i) (x.down s p)
  have := up_pullbacks.{u}
  have := (up_fibration q).mpr hq
  refine ⟨upFunctor.obj Q,upFunctor.map q ≫ t.iso.hom,x.iso.inv ≫ upFunctor.map k,?_,
    inferInstance,small_up Q⟩
  exact (sq.map upFunctor).of_iso x.iso s.iso (Iso.refl _) t.iso
    (x.down_hom s p) (by simp) (s.down_hom t i) (by simp)

theorem small_equivalence_extension (i : A ⟶ B) [Mono i] (p : P ⟶ A) [Fibration p]
    (a : V ⟶ B) [Fibration a] (π : E ⟶ A) (m : E ⟶ V)
    (base : IsPullback π m i a) (g : P ⟶ E) [WeakEquivalence g] (gp : g ≫ π = p)
    (hP : CellSmall P) (hA : CellSmall A) (hB : CellSmall B) (hV : CellSmall V) :
    ∃ (Q : Cubes.{u+1}) (k : P ⟶ Q) (f : Q ⟶ V), k ≫ f = g ≫ m ∧
      IsPullback p k i (f ≫ a) ∧ Fibration (f ≫ a) ∧ WeakEquivalence f ∧ CellSmall Q := by
  let x := reduce hP
  let s := reduce hA
  let t := reduce hB
  let v := reduce hV
  let y := reduce (cells_of_small π (small_pullback base.flip (small_of_cells a hV)) hA)
  have := s.mono t i
  have := x.fib s p
  have := v.fib t a
  have := x.weak y g
  obtain ⟨Q,k,f,e,sq,hq,hf⟩ := Simplicial.UniverseExtension.equivalence_extension
    cubicalCofibrations (fun _ _ _ _ => inferInstance)
    _ _ _ _ _ (y.pullback s v t base) (x.down y g)
    (show x.down y g ≫ y.down s π = x.down s p by rw [Reduction.map_comp,gp])
  have := up_pullbacks.{u}
  have := (up_fibration _).mpr hq
  have := (up_weak _).mpr hf
  have w : upFunctor.map (f ≫ v.down t a) ≫ t.iso.hom =
      (upFunctor.map f ≫ v.iso.hom) ≫ a := by
    rw [Functor.map_comp,Category.assoc,v.down_hom,Category.assoc]
  refine ⟨upFunctor.obj Q,x.iso.inv ≫ upFunctor.map k,upFunctor.map f ≫ v.iso.hom,
    ?_,?_,?_,inferInstance,small_up Q⟩
  · rw [Category.assoc,← Category.assoc (upFunctor.map k),← Functor.map_comp,e,
      Reduction.map_comp,x.down_hom,Iso.inv_hom_id_assoc]
  · exact (sq.map upFunctor).of_iso x.iso s.iso (Iso.refl _) t.iso
      (x.down_hom s p) (by simp) (s.down_hom t i) (by simpa using w)
  · rw [← w]; infer_instance

end RSTT.Triangulated.Universe
