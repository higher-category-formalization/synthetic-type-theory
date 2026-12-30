import TriangulatedModel.DependentPost

/-!
# A family of dependent products with a changing parameter

The composite display of the dependent product over H classifies
a parameter in H and a section indexed by A. The formulas use the
original pullbacks over the common base.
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


namespace HomotopyPushout.Family
open Universe Universe.Split
variable {B : Cubes.{u}} {A H K L : Over B}
variable (Z : Over (pullback H.hom A.hom))


open Section

abbrev index (H A : Over B) := Over.mk (first H A)
abbrev sections := allSections (X := index H A) Z
abbrev total := Over.mk ((sections Z).hom ≫ H.hom)

def parameter : total Z ⟶ H := Over.homMk (sections Z).hom rfl

variable (m : K ⟶ total Z)

theorem proj : m.left ≫ (sections Z).hom = (m ≫ parameter Z).left := rfl

abbrev lifted := pullback.lift (first K A ≫ m.left) (changeBase (m ≫ parameter Z) A)
  (show (first K A ≫ m.left) ≫ (sections Z).hom =
      changeBase (m ≫ parameter Z) A ≫ first H A by rw [Category.assoc,proj,change_first])

theorem lift_second : lifted Z m ≫ pullback.snd (Products.display (first H A) Z.hom) (first H A) =
    changeBase (m ≫ parameter Z) A := pullback.lift_snd _ _ _

def value := lifted Z m ≫ Products.ev (first H A) Z.hom

theorem over : value Z m ≫ Z.hom = changeBase (m ≫ parameter Z) A := by
  rw [value,Category.assoc,Products.ev_over]
  exact pullback.lift_snd _ _ _

theorem change_comp (A : Over B) (a : K ⟶ L) (b : L ⟶ H) :
    changeBase (a ≫ b) A = changeBase a A ≫ changeBase b A :=
  congrArg (fun i => Over.Hom.left i) ((product A).map_comp a b)

theorem natural (a : L ⟶ K) :
    value Z (a ≫ m) = changeBase a A ≫ value Z m := by
  have e : lifted Z (a ≫ m) = changeBase a A ≫ lifted Z m := by
    apply pullback.hom_ext
    · rw [lifted,lifted,pullback.lift_fst,Category.assoc,pullback.lift_fst,
        ← Category.assoc,change_first,Category.assoc]
      rfl
    · rw [lifted,lifted,pullback.lift_snd,Category.assoc (changeBase a A),pullback.lift_snd,
        Category.assoc,change_comp]
  rw [value,e,Category.assoc,value]

theorem square (A : Over B) (h : K ⟶ H) :
    IsPullback (changeBase h A) (first K A) (first H A) h.left := (change_square h A).flip

theorem unique (h : K ⟶ H) (b : pullback K.hom A.hom ⟶ Z.left)
    (e : b ≫ Z.hom = changeBase h A) :
    ∃! t : K ⟶ total Z, t ≫ parameter Z = h ∧ value Z t = b := by
  obtain ⟨f,⟨v,k,u,w,q⟩,un⟩ := Products.universal _ _ (square A h) b e
  let t : K ⟶ total Z := Over.homMk f (by
    change f ≫ (sections Z).hom ≫ H.hom = _
    rw [← Category.assoc]
    exact (congrArg (· ≫ H.hom) v).trans (Over.w h))
  have l : t ≫ parameter Z = h := Over.OverMorphism.ext v
  have z : k = lifted Z t := by
    apply pullback.hom_ext
    · exact u.trans (pullback.lift_fst _ _ _).symm
    · rw [lift_second,l]
      exact w
  refine ⟨t,⟨l,by rw [value,← z,q]⟩,?_⟩
  rintro a ⟨g,b'⟩
  apply Over.OverMorphism.ext
  apply un
  refine ⟨congrArg (fun i => Over.Hom.left i) g,lifted Z a,pullback.lift_fst _ _ _,?_,b'⟩
  rw [lift_second,g]

theorem ext {m n : K ⟶ total Z} (h : m ≫ parameter Z = n ≫ parameter Z)
    (e : value Z m = value Z n) : m = n :=
  (unique Z _ _ (over Z n)).unique ⟨h,e⟩ ⟨rfl,rfl⟩

end HomotopyPushout.Family
end RSTT.Triangulated
