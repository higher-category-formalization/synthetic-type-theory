import ModalUniverses.AtPoint

/-!
The counit in a general modal context. In each horizontal degree the
unresolved domain is the relative target for the initial vertex.
-/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4800

namespace World.Relative
open Lock Rules OpenCodes.Geometry AtPoint
local instance kanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {G : World.{u}} (T : Fam G.lock)
abbrev family := T.pull G.unit

private abbrev face (n : ℕ) := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0

private theorem base (n : ℕ) :
    (Reedy.obj G.obj).map (face n).op ≫ (map (family T).name).app (.op ⦋0⦌) =
      (map (G.name T.name)).app (.op ⦋n⦌) := by
  ext j z
  have h := G.unit.nat (.vertex 0 : Transfer.Arrow 0 n) (Transfer.Arrow.id j.unop.len) z
  change G.unit.app _ = Lock.restrict (Transfer.Arrow.id j.unop.len) _ at h
  rw [restrict_id] at h
  exact congrArg (T.name.app (m:=0)) h

private theorem source (n : ℕ) :
    (map (unresolved (G:=G) T)).app (.op ⦋n⦌) ≫
      (Reedy.obj (family T).total).map (face n).op ≫
        (map (Sec.var T.d.p (family T).name).map).app (.op ⦋0⦌) =
          (map (Sec.var (flatMap T.d.p) (G.name T.name)).map).app (.op ⦋n⦌) := by
  ext j z
  let r : Transfer.Arrow n 0 := ⟨fun _ => 0, fun _ => Fin.le_refl 0⟩
  change T.d.E.pull (.vertex 0) (Transfer.Arrow.id j.unop.len) (T.d.E.pull r (Transfer.Arrow.id _) z.val.2) = z.val.2
  rw [T.d.E.comp]
  have r0 : r.comp (.vertex 0) = Transfer.Arrow.id 0 :=
    Transfer.Arrow.ext fun _ => (show ∀ i j : Fin 1, i = j by decide) _ _
  rw [r0]
  exact T.d.E.id _

private theorem square (n : ℕ) :
    IsPullback ((map (unresolved (G:=G) T)).app (.op ⦋n⦌) ≫
        (Reedy.obj (family T).total).map (face n).op)
      ((map (pop (G:=G) T)).app (.op ⦋n⦌))
      ((map (family T).projection).app (.op ⦋0⦌))
      ((Reedy.obj G.obj).map (face n).op) := by
  have h := ((CategoryTheory.evaluation _ _).obj (.op ⦋0⦌)).map_isPullback
    (Reedy.context T.d.p (family T).name)
  apply IsPullback.of_right _ _ h
  · erw [Category.assoc, source T n, base T n]
    exact ((CategoryTheory.evaluation _ _).obj (.op ⦋n⦌)).map_isPullback
      (Reedy.context (flatMap T.d.p) (G.name T.name))
  · rfl

private theorem vertex (X : BisimplicialSet.{u}) (n : ℕ) :
    horizontalRestriction X (horizontalInitialVertex n) ≫
      (horizontalWeightedLimitStdSimplex X 0).hom =
      (horizontalWeightedLimitStdSimplex X n).hom ≫ X.map (face n).op :=
  (CategoryTheory.Arrow.w (horizontalRestrictionStdSimplexArrowIso X (face n)).hom).symm

private theorem relative (n : ℕ) :
    IsPullback ((map (unresolved (G:=G) T)).app (.op ⦋n⦌) ≫
        (horizontalWeightedLimitStdSimplex (Reedy.obj (family T).total) n).inv ≫
        horizontalRestriction (Reedy.obj (family T).total) (horizontalInitialVertex n))
      ((map (pop (G:=G) T)).app (.op ⦋n⦌) ≫
        (horizontalWeightedLimitStdSimplex (Reedy.obj G.obj) n).inv)
      (horizontalWeightedLimitMap (map (family T).projection) Δ[0])
      (horizontalRestriction (Reedy.obj G.obj) (horizontalInitialVertex n)) := by
  let X := Reedy.obj (family T).total
  let Y := Reedy.obj G.obj
  refine (square T n).of_iso (Iso.refl _) (horizontalWeightedLimitStdSimplex X 0).symm
    (horizontalWeightedLimitStdSimplex Y n).symm (horizontalWeightedLimitStdSimplex Y 0).symm
    ?_ ?_ ?_ ?_
  · simp only [Iso.symm_hom,Iso.refl_hom,Category.id_comp,Category.assoc]
    apply (cancel_mono (horizontalWeightedLimitStdSimplex X 0).hom).mp
    simp only [Category.assoc, vertex, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,X]
  · rw [Iso.refl_hom,Category.id_comp]; rfl
  · apply (cancel_mono (horizontalWeightedLimitStdSimplex Y 0).hom).mp
    simp only [Iso.symm_hom,Y,X,Category.assoc, horizontalWeightedLimitStdSimplex_natural,
      Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  · apply (cancel_mono (horizontalWeightedLimitStdSimplex Y 0).hom).mp
    simp only [Y,Iso.symm_hom,Category.assoc,vertex,Iso.inv_hom_id,Category.comp_id,Iso.inv_hom_id_assoc]

private theorem gap (n : ℕ) :
    IsIso (((map (unresolved (G:=G) T)).app (.op ⦋n⦌)) ≫
      (horizontalWeightedLimitStdSimplex (Reedy.obj (family T).total) n).inv ≫
      relativeHorizontalRestriction (map (family T).projection) (horizontalInitialVertex n)) := by
  suffices (map (unresolved (G:=G) T)).app (.op ⦋n⦌) ≫
      (horizontalWeightedLimitStdSimplex (Reedy.obj (family T).total) n).inv ≫
      relativeHorizontalRestriction (map (family T).projection) (horizontalInitialVertex n) =
      (relative T n).isoPullback.hom by rw [this]; infer_instance
  apply pullback.hom_ext
  · rw [IsPullback.isoPullback_hom_fst, Category.assoc,Category.assoc,
      relativeHorizontalRestriction_fst]
  · rw [IsPullback.isoPullback_hom_snd, Category.assoc,Category.assoc,
      relativeHorizontalRestriction_snd]
    apply (cancel_mono (horizontalWeightedLimitStdSimplex (Reedy.obj G.obj) n).hom).mp
    simp only [Category.assoc,horizontalWeightedLimitStdSimplex_natural,Iso.inv_hom_id_assoc,
      Iso.inv_hom_id,Category.comp_id]
    rfl

private theorem weak_iff {X Y Z W : SSet.{u}} (f : X ⟶ Y) (i : Y ⟶ Z) [IsIso i]
    (p : Z ⟶ W) [IsIso (f ≫ i ≫ p)] : WeakEquivalence f ↔ WeakEquivalence p := by
  constructor
  · intro h
    have : WeakEquivalence (f ≫ i) := inferInstance
    exact weakEquivalence_of_precomp_of_fac (Category.assoc f i p)
  · intro h
    exact weakEquivalence_of_postcomp_of_fac (show f ≫ (i ≫ p) = f ≫ i ≫ p from rfl)

private theorem level (n : ℕ) :
    WeakEquivalence ((map (unresolved (G:=G) T)).app (.op ⦋n⦌)) ↔
    (monomorphisms SSet.{u}).rlp
      (relativeHorizontalRestriction (map (family T).projection) (horizontalInitialVertex n)) := by
  have : Mono (horizontalInitialVertex.{u} n) := by
    apply (NatTrans.mono_iff_mono_app _).mpr; intro d
    apply (mono_iff_injective _).mpr
    exact fun _ _ _ => ULift.ext (SimplexCategory.isTerminalZero.hom_ext _ _)
  have h := (isReedyFibration_iff_relativeHorizontalRestriction_mono _).mp
    (TypeOver.projection_fib (family T)) (horizontalInitialVertex n)
  rw [← SSet.modelCategoryQuillen.cofibrations_eq,cofibrations_rlp,mem_trivialFibrations_iff,
    and_iff_right h]
  have := gap T n
  exact weak_iff _ (horizontalWeightedLimitStdSimplex (Reedy.obj (family T).total) n).inv _

theorem left :
    Nonempty (criterion (G:=G) T).Value ↔ IsReedyLeftFibration (map (family T).projection) := by
  rw [independent]
  constructor
  · intro h
    exact ⟨TypeOver.projection_fib _,fun n => (level T n).mp ((weakEquivalence_iff _).mpr (h _))⟩
  · rintro ⟨_,h⟩ ⟨⟨n⟩⟩
    exact (weakEquivalence_iff _).mp ((level T n).mpr (h n))

end World.Relative
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
