import TriangulatedModel.ProductChange
import TriangulatedModel.Functions

/-!
# Compare a dependent product to the split function family

The comparison is cartesian. Its effect on sections computes on
the newest variable, using evaluation in the given product.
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



namespace Context.Family
variable {Γ D : Cubes.{u}} (A : Family Γ) (C : Family A.total)
    {q : D ⟶ A.total} {i : D ⟶ C.d.E} (s : IsPullback i q C.d.p C.name)

def compareOutput (s : IsPullback i q C.d.p C.name) :
    D ⟶ pullback (Display.read A.d C.d) C.d.p :=
  pullback.lift (q ≫ A.input C) i ((Category.assoc _ _ _).trans
    ((congrArg (q ≫ ·) (A.input_read C)).trans s.w.symm))

include s

@[reassoc] theorem compareOutput_fst :
    A.compareOutput C s ≫ Display.output A.d C.d = q ≫ A.input C := pullback.lift_fst _ _ _

@[reassoc] theorem compareOutput_snd :
    A.compareOutput C s ≫ Display.result A.d C.d = i := pullback.lift_snd _ _ _

theorem compareOutput_square :
    IsPullback (A.compareOutput C s) q (Display.output A.d C.d) (A.input C) := by
  refine IsPullback.of_right ?_ (A.compareOutput_fst C s)
    (IsPullback.of_hasPullback (Display.read A.d C.d) C.d.p).flip
  change IsPullback (A.compareOutput C s ≫ Display.result A.d C.d) _ _ _
  rw [compareOutput_snd,input_read]
  exact s

abbrev piTag := Products.comparison (A.input_square C) (A.compareOutput_square C s)

theorem piTag_square :
    IsPullback (A.piTag C s) (Products.display A.projection q) (A.pi C).d.p (A.pi C).name :=
  Products.comparison_square _ _

variable (z : Γ ⟶ Products.object A.projection q)
  (hz : z ≫ Products.display A.projection q = 𝟙 Γ)

def piValue (s : IsPullback i q C.d.p C.name)
    (hz : z ≫ Products.display A.projection q = 𝟙 Γ) :
    (A.pi C).Value :=
  ⟨z ≫ A.piTag C s,by
    rw [Category.assoc,(A.piTag_square C s).w,← Category.assoc,hz,Category.id_comp]⟩

omit s in
def applyHere (hz : z ≫ Products.display A.projection q = 𝟙 Γ) :
    A.total ⟶ pullback (Products.display A.projection q) A.projection :=
  pullback.lift (A.projection ≫ z) (𝟙 _) (by rw [Category.assoc,hz,Category.comp_id,Category.id_comp])

include hz

theorem piValue_beta :
    (A.body C (A.piValue C z s hz)).val =
      A.applyHere z hz ≫ Products.ev A.projection q ≫ i := by
  let r := Products.compareArg (A.input_square C) (A.compareOutput_square C s)
  have f : r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ A.piTag C s :=
    Products.compareArg_fst _ _
  have g : r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ A.input C :=
    Products.compareArg_snd _ _
  have h : r ≫ A.evaluate C = Products.ev A.projection q ≫ A.compareOutput C s :=
    Products.compareArg_ev _ _
  have b : A.plug C (A.piValue C z s hz) = A.applyHere z hz ≫ r := by
    apply pullback.hom_ext
    · rw [plug_fst,Category.assoc]
      exact (congrArg (A.applyHere z hz ≫ ·) f).trans
        (by rw [applyHere,pullback.lift_fst_assoc,Category.assoc];rfl) |>.symm
    · rw [plug_snd,Category.assoc]
      exact ((congrArg (A.applyHere z hz ≫ ·) g).trans
        (by rw [applyHere,pullback.lift_snd_assoc,Category.id_comp])).symm
  dsimp only [body]
  rw [b,Category.assoc,← Category.assoc r,h,Category.assoc,compareOutput_snd]

end Context.Family
end RSTT.Triangulated
