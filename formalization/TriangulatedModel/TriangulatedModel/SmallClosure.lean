import TriangulatedModel.Products
import TriangulatedModel.SmallExtension

/-!
# Closure of small displays

Over a pointwise small diagram, sections of a small map are small even
if both its domain and codomain have large cells. Testing this statement
at each representable yields smallness of the map. These two directions
implement the size calculation for dependent products.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Universe
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] kanQuillenModelCategory

variable {D E B X : Cubes.{u+1}} {p : E ⟶ B} {q : D ⟶ E}

theorem small_comp (hp : IsSmall p) (hq : IsSmall q) : IsSmall (q ≫ p) := by
  intro j y
  have : Small.{u} (Fiber (raw.map p) y) := hp j y
  have : ∀ x : Fiber (raw.map p) y, Small.{u} (Fiber (raw.map q) x.val) :=
    fun x => hq j x.val
  let pack : Fiber (raw.map (q ≫ p)) y → Σ x : Fiber (raw.map p) y, Fiber (raw.map q) x.val :=
    fun z => ⟨⟨(raw.map q).app j z.val,z.2⟩,⟨z.val,rfl⟩⟩
  apply small_of_injective (f := pack)
  intro x z e
  exact Subtype.ext (congrArg (fun a : Σ x : Fiber (raw.map p) y, Fiber (raw.map q) x.val =>
    a.2.val) e)

theorem small_sections (hp : IsSmall p) (x : X ⟶ B) (hX : CellSmall X) :
    Small.{u} (Over.mk x ⟶ Over.mk p) := by
  have : ∀ j, Small.{u} ((raw.obj X).obj j) := fun j => hX j.1 j.2
  have : ∀ j y, Small.{u} (Fiber (raw.map p) ((raw.map x).app j y)) :=
    fun j y => hp j _
  let pack : (Over.mk x ⟶ Over.mk p) → ∀ j y, Fiber (raw.map p) ((raw.map x).app j y) :=
    fun f j y => ⟨(raw.map f.left).app j y,
      ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun t => raw.map t)
        (Over.w f)) j) y⟩
  apply small_of_injective (f := pack)
  intro f g e
  apply Over.OverMorphism.ext
  apply raw.map_injective
  apply NatTrans.ext
  funext j
  apply ConcreteCategory.hom_ext
  intro y
  exact congrArg Subtype.val (congrFun (congrFun e j) y)

namespace Cells

abbrev shape (j : Site) := diagram.obj (Chart.R.{u} j)

theorem small (j : Site) : CellSmall (shape.{u} j) := by
  intro z d
  change Small.{u} (ULift.{u+1} (j ⟶ (z,d)))
  infer_instance

def cell {j : Site} (x : (raw.obj X).obj j) : shape.{u} j ⟶ X :=
  diagram.map (Chart.point x) ≫ uncurryEquiv.unitIso.inv.app X

theorem cell_injective {j : Site} : Function.Injective (cell (j := j) (X := X)) := by
  intro x y e
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun t => raw.map t) e) j)
    (show (raw.obj (shape.{u} j)).obj j from ⟨𝟙 j⟩)
  change (raw.obj X).map (𝟙 j) x = (raw.obj X).map (𝟙 j) y at h
  rw [(raw.obj X).map_id] at h
  exact h

theorem cell_natural {j : Site} (x : (raw.obj E).obj j) :
    cell (X := E) x ≫ p = cell (X := B) ((raw.map p).app j x) := by
  apply raw.map_injective
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro z
  exact nat (raw.map p) z.down x

end Cells

theorem small_of_sections (h : ∀ ⦃Y : Cubes.{u+1}⦄ (x : Y ⟶ B), CellSmall Y →
    Small.{u} (Over.mk x ⟶ Over.mk p)) : IsSmall p := by
  intro j y
  let x := Cells.cell (X := B) y
  have := h x (Cells.small j)
  let pack : Fiber (raw.map p) y → (Over.mk x ⟶ Over.mk p) := fun z =>
    Over.homMk (Cells.cell (X := E) z.val) (by change _ ≫ p = x; rw [Cells.cell_natural,z.2])
  apply small_of_injective (f := pack)
  intro a b e
  exact Subtype.ext (Cells.cell_injective (X := E) (congrArg (fun t => Over.Hom.left t) e))

theorem small_pi (hp : IsSmall p) (hq : IsSmall q) : IsSmall (Products.display p q) := by
  apply small_of_sections
  intro Y x hY
  have h : CellSmall (pullback x p) :=
    cells_of_small (pullback.fst x p) (small_pullback (IsPullback.of_hasPullback x p).flip hp) hY
  have : Small.{u} ((Over.pullback p).obj (Over.mk x) ⟶ Over.mk q) :=
    small_sections hq (pullback.snd x p) h
  exact small_of_injective ((Products.adj p).homEquiv (Over.mk x) (Over.mk q)).symm.injective

theorem small_sections_iff : IsSmall p ↔
    ∀ ⦃Y : Cubes.{u+1}⦄ (x : Y ⟶ B), CellSmall Y → Small.{u} (Over.mk x ⟶ Over.mk p) :=
  ⟨fun h _ x => small_sections h x,small_of_sections⟩

theorem small_left {r : D ⟶ B} (w : q ≫ p = r) (hr : IsSmall r) : IsSmall q := by
  intro j y
  have := hr j ((raw.map p).app j y)
  let pack : Fiber (raw.map q) y → Fiber (raw.map r) ((raw.map p).app j y) := fun x =>
    ⟨x.val,by rw [← w,raw.map_comp,NatTrans.comp_app,types_comp_apply,x.2]⟩
  apply small_of_injective (f := pack)
  exact fun _ _ e => Subtype.ext (congrArg (fun z : Fiber (raw.map r) ((raw.map p).app j y) => z.val) e)

abbrev HasCode (p : E ⟶ B) : Prop :=
  ∃ (a : B ⟶ U.{u}) (k : E ⟶ Total.{u}), IsPullback k p generic a

theorem HasCode.sigma (hp : HasCode p) (hq : HasCode q) : HasCode (q ≫ p) := by
  obtain ⟨sp,fp⟩ := (recognized _).mp hp
  obtain ⟨sq,fq⟩ := (recognized _).mp hq
  exact classify _ (small_comp sp sq)

theorem HasCode.pi (hp : HasCode p) (hq : HasCode q) : HasCode (Products.display p q) := by
  obtain ⟨sp,fp⟩ := (recognized _).mp hp
  obtain ⟨sq,fq⟩ := (recognized _).mp hq
  exact (recognized _).mpr ⟨small_pi sp sq,Products.fibration p q⟩

end RSTT.Triangulated.Universe
