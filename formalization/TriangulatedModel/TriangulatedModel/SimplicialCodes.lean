import TriangulatedModel.RelativeReflection

/-!
# The universe of small simplicial types

A code is a small type and an inhabitant of the equivalence
predicate for its relative unit. For each named family, pullback
of this predicate tests precisely the unit of that family.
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


open MonoidalCategory MonoidalClosed
namespace Reflect

open Universe
local instance : embed.{u}.IsRightAdjoint := inclusion.isRightAdjoint


open Universe.Split

variable {E B D A : Cubes.{u}} {p : E ⟶ B} {k : D ⟶ E} {d : D ⟶ A} {f : A ⟶ B}

theorem compare_act (s : IsPullback k d p f) :
    s.flip.isoPullback.hom ≫ ((act (unit p)).app (Over.mk f)).left =
      (unit d).left ≫ (change_square s).flip.isoPullback.hom := by
  apply pullback.hom_ext (f := f) (g := (family p).hom)
  · rw [Category.assoc,Category.assoc,(change_square s).flip.isoPullback_hom_fst]
    exact (congrArg (s.flip.isoPullback.hom ≫ ·) (act_first (unit p) (Over.mk f))).trans
      (s.flip.isoPullback_hom_fst.trans (unit_first d).symm)
  · rw [Category.assoc,Category.assoc,(change_square s).flip.isoPullback_hom_snd,natural]
    exact (congrArg (s.flip.isoPullback.hom ≫ ·) (act_second (unit p) (Over.mk f))).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (unit p).left) s.flip.isoPullback_hom_snd))

theorem local_iff (s : IsPullback k d p f) :
    Local d ↔ WeakEquivalence ((act (unit p)).app (Over.mk f)).left := by
  rw [← weakEquivalence_precomp_iff s.flip.isoPullback.hom,compare_act s,weakEquivalence_postcomp_iff]
  rfl

theorem classified_iff [Fibration p] (s : IsPullback k d p f) :
    (∃ a : A ⟶ Fibers.isEquiv (unit p), a ≫ Fibers.proof (unit p) = f) ↔ Local d := by
  have : Fibration (Over.mk p).hom := inferInstanceAs (Fibration p)
  have := relative p
  exact (Fibers.detects _ f).trans (local_iff s).symm

namespace Codes

abbrev space := Fibers.isEquiv (unit generic.{u})
abbrev forget : space.{u} ⟶ Universe.U := Fibers.proof (unit generic)
abbrev display := pullback.fst forget.{u} generic

local instance : Fibration generic.{u} := Universe.fibration

theorem forget_fib : Fibration forget.{u} := by
  have : Fibration (Over.mk generic.{u}).hom := Universe.fibration
  have := relative generic.{u}
  exact Fibers.proof_fibration _

theorem space_fibrant : IsFibrant space.{u} := by
  have := Universe.fibrant.{u}
  have := forget_fib.{u}
  exact isFibrant_of_fibration forget

theorem display_local : Local display.{u} :=
  (classified_iff (IsPullback.of_hasPullback forget.{u} generic).flip).mp ⟨𝟙 _,Category.id_comp _⟩

theorem display_code : HasCode display.{u} := ⟨_,_,(IsPullback.of_hasPullback _ _).flip⟩

variable {D A : Cubes.{u+1}} {d : D ⟶ A} {k : D ⟶ Total.{u}} {a : A ⟶ Universe.U.{u}}

theorem classify (s : IsPullback k d generic a) (hd : Local d) :
    ∃ b : A ⟶ space.{u}, b ≫ forget = a := (classified_iff s).mpr hd

theorem recognize (d : D ⟶ A) :
    (∃ (b : A ⟶ space.{u}) (t : D ⟶ pullback forget generic), IsPullback t d display b) ↔
      HasCode d ∧ Local d := by
  constructor
  · rintro ⟨b,t,s⟩
    have := ((recognized _).mp display_code.{u}).2
    exact ⟨display_code.pull s,pull s display_local⟩
  · rintro ⟨⟨a,k,s⟩,h⟩
    obtain ⟨b,e⟩ := classify s h
    let r := (IsPullback.of_hasPullback forget.{u} generic).flip
    have w : k ≫ generic = (d ≫ b) ≫ forget := by rw [Category.assoc,e,s.w]
    refine ⟨b,r.lift k (d ≫ b) w,IsPullback.of_right ?_ (r.lift_snd _ _ _) r⟩
    rw [r.lift_fst,e]
    exact s

theorem extension {K : Cubes.{u+1}} (s : IsPullback k d generic a) (hd : Local d)
    (i : K ⟶ A) [Mono i] (b : K ⟶ space.{u}) (e : b ≫ forget = i ≫ a) :
    ∃ c : A ⟶ space.{u}, i ≫ c = b ∧ c ≫ forget = a := by
  have sq : CommSq b i forget a := ⟨e⟩
  have : Fibration (Over.mk generic.{u}).hom := Universe.fibration
  have := relative generic.{u}
  have := Fibers.relative (unit generic) sq ((local_iff s).mp hd)
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩

theorem image :
    ∃ (b : L.obj Universe.U.{u} ⟶ space.{u})
      (t : L.obj Total.{u} ⟶ pullback forget generic),
      IsPullback t (L.map generic) display b :=
  (recognize _).mpr ⟨classified ⟨𝟙 _,𝟙 _,IsPullback.of_horiz_isIso
    ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩⟩,on_image _⟩

def hat : L.obj Universe.U.{u} ⟶ space.{u} := image.choose
def imageTag := image.{u}.choose_spec.choose

theorem image_square : IsPullback imageTag.{u} (L.map generic) display hat :=
  image.choose_spec.choose_spec

def reflect : Universe.U.{u} ⟶ space.{u} := η.app _ ≫ hat
def tag := toTotal generic.{u} ≫ imageTag

theorem reflected_square : IsPullback tag.{u} (family generic).hom display reflect :=
  (square generic).paste_horiz image_square

theorem decode_reflect (s : IsPullback k d generic a) :
    IsPullback (change s ≫ tag) (family d).hom display (a ≫ reflect) :=
  (change_square s).paste_horiz reflected_square

end Codes
end Reflect
end RSTT.Triangulated
