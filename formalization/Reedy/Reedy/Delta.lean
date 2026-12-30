import Reedy.Rectangle
import Reedy.Display
import Reedy.Prism
import Weighted

/-! The two interval inclusions used in A.21 and A.27, as actual
morphisms of Mathlib simplicial sets. -/
open CategoryTheory Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
open Double
universe u


noncomputable section
set_option backward.isDefEq.respectTransparency false

def simplices (d : ℕ) : space.{u} (shape (simplex d)) ≅ Δ[d] where
  hom := {
    app _ := TypeCat.ofHom fun z => encode ((Simplex.iso d).inv.app z.down)
    naturality _ _ f := by
      apply ConcreteCategory.hom_ext; intro x
      exact congrArg encode ((Simplex.iso d).inv.nat (read f.unop) x.down) }
  inv := {
    app _ := TypeCat.ofHom fun z => ⟨(Simplex.iso d).toMap.app (decode z)⟩
    naturality _ _ f := by
      apply ConcreteCategory.hom_ext; intro x
      exact congrArg ULift.up ((Simplex.iso d).toMap.nat (read f.unop) (decode x)) }
  hom_inv_id := by
    ext i z
    exact ULift.ext ((Simplex.iso d).right z.down)
  inv_hom_id := by
    apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro z
    exact (congrArg encode ((Simplex.iso d).left (decode z))).trans (encode_decode z)

abbrev start := inclusion (faceInSimplex 1 1)

def ptIso : space.{u} (shape (face 1 1)) ≅ Δ[0] where
  hom := {
    app _ := TypeCat.ofHom fun _ => encode ⟨fun _ => 0, fun _ => le_rfl⟩
    naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro z; rfl }
  inv := {
    app _ := TypeCat.ofHom fun _ =>
      ⟨(Faces.single (d := 1) 1).comparison.toMap.app
        ⟨⟨fun _ => 0,fun _ => le_rfl⟩,1,rfl,fun _ => by change (0 : Fin 2) ≠ 1; decide⟩⟩
    naturality _ _ f := by
      apply ConcreteCategory.hom_ext; intro z
      exact congrArg ULift.up ((Faces.single (d := 1) 1).comparison.toMap.nat (read f.unop)
        ⟨⟨fun _ => 0,fun _ => le_rfl⟩,1,rfl,fun _ => by change (0 : Fin 2) ≠ 1; decide⟩) }
  hom_inv_id := by
    ext i z
    apply ULift.ext
    let e := (Faces.single (d := 1) 1).comparison
    refine Eq.trans ?_ (e.right z.down)
    apply congrArg e.toMap.app
    apply Subtype.ext; apply Transfer.Arrow.ext; intro k
    obtain ⟨t,h,v⟩ := (e.inv.app z.down).property
    have ht : t = 1 := h
    rw [ht] at v
    exact (show ∀ x : Fin 2, x ≠ 1 → 0 = x by decide) _ (v k)
  inv_hom_id := by
    apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro z
    apply SSet.stdSimplex.ext; intro k
    exact (show ∀ i j : Fin 1, i = j by decide) _ _

def startIso : CategoryTheory.Arrow.mk (weight.{u} start) ≅ CategoryTheory.Arrow.mk endpoint := by
  refine CategoryTheory.Arrow.isoMk ptIso (simplices 1) ?_
  rw [← cancel_epi ptIso.inv, ← Category.assoc, CategoryTheory.Iso.inv_hom_id, Category.id_comp]
  apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro z
  change _ = encode (Simplex.decode (Simplex.encode
    (⟨fun _ => 0,fun _ => le_rfl⟩ : Transfer.Arrow m 1)))
  rw [Simplex.decode_encode]
  apply SSet.stdSimplex.ext; intro k
  change (Δ[0] : SSet.{u}) _⦋m⦌ at z
  have : z k = 0 := (show ∀ i : Fin 1, i = 0 by decide) _
  change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (z k) = 0
  rw [this]; rfl

theorem horn_mem {k : ℕ} (x : (Δ[2] : SSet.{u}) _⦋k⦌) :
    x ∈ (SSet.horn 2 1).obj _ ↔ Faces.In (fun i => i ≠ 1) (decode x) := by
  rw [SSet.mem_horn_iff_notMem_range]
  simp only [Set.mem_range, not_exists, exists_prop]
  rfl

def innerIso : space.{u} (shape horn₂₁) ≅ (SSet.horn 2 1 : SSet.{u}) where
  hom := {
    app _ := TypeCat.ofHom fun z =>
      ⟨encode (Faces.inner.comparison.inv.app z.down).val,
        (horn_mem _).mpr (Faces.inner.comparison.inv.app z.down).property⟩
    naturality _ _ f := by
      apply ConcreteCategory.hom_ext; intro z
      exact Subtype.ext (congrArg (fun y : (Faces.subset (fun i : Fin 3 => i ≠ 1)).level _ => encode y.val)
        (Faces.inner.comparison.inv.nat (read f.unop) z.down)) }
  inv := {
    app _ := TypeCat.ofHom fun z => ⟨Faces.inner.comparison.toMap.app
      ⟨decode z.val, (horn_mem _).mp z.property⟩⟩
    naturality _ _ f := by
      apply ConcreteCategory.hom_ext; intro z
      exact congrArg ULift.up (Faces.inner.comparison.toMap.nat (read f.unop)
        ⟨decode z.val,(horn_mem _).mp z.property⟩) }
  hom_inv_id := by
    apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro z
    exact ULift.ext (Faces.inner.comparison.right z.down)
  inv_hom_id := by
    apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro z
    exact Subtype.ext ((congrArg (fun y : (Faces.subset (fun i : Fin 3 => i ≠ 1)).level _ => encode y.val)
      (Faces.inner.comparison.left ⟨decode z.val,(horn_mem _).mp z.property⟩)).trans
        (encode_decode z.val))

def hornIso : CategoryTheory.Arrow.mk (weight.{u} (inclusion horn₂₁InSimplex)) ≅
    CategoryTheory.Arrow.mk (SSet.horn 2 1).ι :=
  CategoryTheory.Arrow.isoMk innerIso (simplices 2) (by rfl)

end
end RSTT.Simplicial.Transfer.Reedy
