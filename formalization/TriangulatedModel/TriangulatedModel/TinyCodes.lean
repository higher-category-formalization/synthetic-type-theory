import TriangulatedModel.SimplicialUniverse

/-!
# Small dependent transpose and the comparison after flat replacement

The right adjoint to every finite power preserves small maps. Hence
the witness display, pulled back along the unit, is classified at
the input level. The transpose at a pair of types is still an
internal equivalence after replacing both raw flat mapping types.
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


open MonoidalCategory
namespace Transpose
open Universe

variable (n : ℕ)
variable {E B X : Cubes.{u+1}}

theorem small (p : E ⟶ B) (hp : IsSmall p) : IsSmall ((Tiny.R n).map p) := by
  apply small_of_sections
  intro X x h
  let g := ((Tiny.adj n).homEquiv X B).symm x
  let unpack : (Over.mk x ⟶ Over.mk ((Tiny.R n).map p)) → (Over.mk g ⟶ Over.mk p) :=
    fun f => Over.homMk (((Tiny.adj n).homEquiv X E).symm f.left) (by
      change _ ≫ p = _
      rw [← Adjunction.homEquiv_naturality_right_symm]
      exact congrArg ((Tiny.adj n).homEquiv X B).symm (Over.w f))
  have h' : CellSmall ((Tiny.P n).obj X) := fun _ d => h _ d
  have := small_sections hp g h'
  apply small_of_injective (f := unpack)
  intro a b e
  exact Over.OverMorphism.ext (((Tiny.adj n).homEquiv X E).symm.injective
    (congrArg (fun y => Over.Hom.left y) e))

theorem classified (p : E ⟶ B) (hp : HasCode p) :
    HasCode ((Tiny.R n).map p) := by
  obtain ⟨s,f⟩ := (recognized _).mp hp
  exact (recognized _).mpr ⟨small n _ s,preserve_fib (Tiny.quillen n) _⟩

theorem dependent (p : E ⟶ (Tiny.P n).obj B) (hp : HasCode p) :
    HasCode (Tiny.witness n p) :=
  (classified n p hp).pull (IsPullback.of_hasPullback _ _)

theorem at_level (A : Cubes.{u+1}) (h : HasCode (terminal.from A)) :
    HasCode (terminal.from ((Tiny.R n).obj A)) := by
  let _ := (Tiny.adj.{u+1} n).isRightAdjoint
  obtain ⟨s,f⟩ := (recognized _).mp (classified n _ h)
  have ht := terminalIsTerminal.isTerminalObj (Tiny.R.{u+1} n) _
  have fi := (isFibrant_iff_of_isTerminal _ ht).mpr f
  have w : IsSmall (terminal.from ((Tiny.R n).obj A)) := by
    let q := terminal.from ((Tiny.R n).obj (⊤_ Cubes.{u+1}))
    have : IsIso q := isIso_of_isTerminal ht terminalIsTerminal _
    have hs : IsSmall q := by
      intro I y
      have : Subsingleton (Fiber (raw.map q) y) := by
        constructor
        intro a b
        exact Subtype.ext ((mono_iff_injective _).mp (inferInstanceAs (Mono ((raw.map q).app I)))
          (a.property.trans b.property.symm))
      infer_instance
    rw [terminalIsTerminal.hom_ext (terminal.from ((Tiny.R n).obj A))
      ((Tiny.R n).map (terminal.from A) ≫ q)]
    exact small_comp hs s
  exact (recognized _).mpr ⟨w,(isFibrant_iff _).mp fi⟩

variable (A D : Cubes.{u})

abbrev rawMap :
    discrete.obj (Flat.Hom D ((Tiny.R n).obj A)) ⟶
      discrete.obj (Flat.Hom ((Tiny.P n).obj D) A) :=
  constant.map ((transpose D n).hom.app A)

variable (S : Flat.Model (Flat.Hom D ((Tiny.R n).obj A)))
    (T : Flat.Model (Flat.Hom ((Tiny.P n).obj D) A))

theorem after {g : S.obj ⟶ T.obj} (h : S.into ≫ g = rawMap n A D ≫ T.into) :
    Flat.Invertible g := by
  rw [Flat.internal,← weakEquivalence_precomp_iff S.into,h,weakEquivalence_postcomp_iff]
  unfold rawMap
  infer_instance

theorem axiom8 : ∃ g : S.obj ⟶ T.obj, S.into ≫ g = rawMap n A D ≫ T.into ∧
    Flat.Invertible g := by
  obtain ⟨g,h⟩ := Flat.extend S (rawMap n A D ≫ T.into)
  exact ⟨g,h,after n A D S T h⟩

theorem computes {K : SSet.{u}} (f : D ⊗ constant.obj K ⟶ (Tiny.R n).obj A) :
    constant.map (family D _ K f) ≫ rawMap n A D ≫ T.into =
    constant.map (family ((Tiny.P n).obj D) A K
      ((Tiny.P n).map f ≫ (Tiny.adj n).counit.app A)) ≫ T.into := by
  rw [← transpose_counit,constant.map_comp,Category.assoc]

end Transpose
end RSTT.Triangulated
