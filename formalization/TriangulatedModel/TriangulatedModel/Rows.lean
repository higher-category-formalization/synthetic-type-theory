import TriangulatedModel.Eligible
/-!
# Strict objectwise classifier

A slot has size u. Codes and arbitrary context diagrams live in
universe u+1. Both formation of the classifying map and its pullback
proof use the full diagram of slots on the cell, including restrictions.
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

namespace Universe

abbrev raw : Cubes.{u} ⥤ Raw.{u} := uncurryEquiv.functor
abbrev diagram : Raw.{u} ⥤ Cubes.{u} := uncurryEquiv.inverse

abbrev IsSmall {E B : Cubes.{u+1}} (p : E ⟶ B) := Sized (raw.map p)

abbrev all := diagram.map forget.{u}

variable {E B X Y : Cubes.{u+1}} {p : E ⟶ B} {q : X ⟶ Y}

theorem small_all : IsSmall all.{u} :=
  fun I y => small_of_injective (genericChart (I := I) y).read.symm.injective

theorem small_pullback {k : X ⟶ E} {f : Y ⟶ B} (s : IsPullback k q p f)
    (hp : IsSmall p) : IsSmall q := by
  intro I y
  let l := (raw.map k).app I
  let b := (raw.map f).app I
  let t := (s.map raw).app I
  let g : Fiber (raw.map q) y → Fiber (raw.map p) (b y) :=
    fun x => ⟨l x.val, (ConcreteCategory.congr_hom t.w x.val).trans (congrArg b x.2)⟩
  have : Function.Injective g := by
    intro x z h
    exact Subtype.ext (Types.ext_of_isPullback t (congrArg Subtype.val h) (x.2.trans z.2.symm))
  have := hp I (b y)
  exact small_of_injective ‹Function.Injective g›

abbrev P := display all.{u}
theorem small_P : IsSmall P.{u} := small_pullback (IsPullback.of_hasPullback _ _) small_all
theorem row_P : RowFib P.{u} := eligible _

variable (h : IsSmall p)

def name (h : IsSmall p) : B ⟶ diagram.obj codes.{u} :=
  uncurryEquiv.unitIso.hom.app B ≫ diagram.map (Chart.classify (shrink h))

def tag (h : IsSmall p) : E ⟶ diagram.obj terms.{u} :=
  uncurryEquiv.unitIso.hom.app E ≫ diagram.map (Chart.tag (shrink h))

theorem square (h : IsSmall p) : IsPullback (tag h) p all (name h) := by
  apply IsPullback.of_forall_isPullback_app
  intro j
  apply IsPullback.of_forall_isPullback_app
  intro d
  exact (Chart.cartesian (shrink h)).app (j,d)

theorem classify_rows (h : IsSmall p) (hp : RowFib p) :
    ∃ (k : E ⟶ pullback all (inclusion all)) (f : B ⟶ locus all),
      IsPullback k p P f :=
  ⟨mark (square h) hp, code (square h) hp, code_square (square h) hp⟩

end Universe
end RSTT.Triangulated
