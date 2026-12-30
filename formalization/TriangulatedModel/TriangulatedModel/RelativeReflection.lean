import TriangulatedModel.Reflection

/-!
# Relative simplicial reflection

Reflect the base and total space, and pull back over the unit of
the original base. The unit and its comparison with any change of
base are actual maps. Locality is a relative weak equivalence.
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


variable {E B D A : Cubes.{u}} (p : E ⟶ B)

abbrev family : Over B := Over.mk (pullback.fst (η.app B) (L.map p))
abbrev toTotal : (family p).left ⟶ L.obj E := pullback.snd _ _

theorem square : IsPullback (toTotal p) (family p).hom (L.map p) (η.app B) :=
  (IsPullback.of_hasPullback _ _).flip

def unit : Over.mk p ⟶ family p :=
  Over.homMk (pullback.lift p (η.app E) (η.naturality p)) (pullback.lift_fst _ _ _)

theorem unit_first : (unit p).left ≫ (family p).hom = p := Over.w _
theorem unit_second : (unit p).left ≫ toTotal p = η.app E := pullback.lift_snd _ _ _

theorem relative [Fibration p] : Fibration (family p).hom := by
  have := fib p
  exact (fibration_iff _).mpr ((fibrations _).of_isPullback (square p) (mem_fibrations _))

def Local (p : E ⟶ B) : Prop := WeakEquivalence (unit p).left

theorem over_terminal (X : Cubes.{u}) [IsFibrant X] :
    Local (terminal.from X) ↔ Simplicial.IsSimp X := by
  have : IsIso (η.app (⊤_ Cubes.{u})) := isIso_of_isTerminal terminalIsTerminal unit_terminal _
  have := (square (terminal.from X)).isIso_fst_of_isIso
  rw [Local, ← weakEquivalence_postcomp_iff _ (toTotal (terminal.from X)), unit_second, criterion]

theorem twice (X : Cubes.{u}) : IsIso (η.app (L.obj X)) := by
  have e : η.app (L.obj X) ≫ embed.map (inclusion.counit.app (restrict.obj X)) =
      𝟙 (L.obj X) := inclusion.right_triangle_components _
  rw [← IsIso.eq_comp_inv] at e
  rw [e.trans (Category.id_comp _)]
  exact inferInstanceAs (IsIso (inv (embed.map (inclusion.counit.app (restrict.obj X)))))

theorem on_image : Local (L.map p) := by
  have := twice E
  have := twice B
  have := (square (L.map p)).isIso_fst_of_isIso
  exact weakEquivalence_of_postcomp_of_fac (unit_second (L.map p))

variable {p} {k : D ⟶ E} {d : D ⟶ A} {f : A ⟶ B} (s : IsPullback k d p f)

def change (s : IsPullback k d p f) : (family d).left ⟶ (family p).left :=
  (square p).lift (toTotal d ≫ L.map k) ((family d).hom ≫ f)
    (by rw [Category.assoc,← L.map_comp,s.w,L.map_comp,← Category.assoc,
      (square d).w,Category.assoc,Category.assoc]; exact congrArg (_ ≫ ·) (η.naturality f).symm)

theorem change_first (s : IsPullback k d p f) :
    change s ≫ (family p).hom = (family d).hom ≫ f := (square p).lift_snd _ _ _
theorem change_second (s : IsPullback k d p f) :
    change s ≫ toTotal p = toTotal d ≫ L.map k := (square p).lift_fst _ _ _

theorem change_square (s : IsPullback k d p f) :
    IsPullback (change s) (family d).hom (family p).hom f := by
  refine IsPullback.of_right ?_ (change_first s) (square p)
  rw [change_second,show f ≫ η.app B = η.app A ≫ L.map f from η.naturality f]
  exact (square d).paste_horiz (lex s)

theorem natural (s : IsPullback k d p f) :
    (unit d).left ≫ change s = k ≫ (unit p).left := by
  apply (square p).hom_ext
  · rw [Category.assoc,change_second,← Category.assoc,unit_second,Category.assoc,unit_second]
    exact (η.naturality k).symm
  · rw [Category.assoc,change_first,← Category.assoc,unit_first,Category.assoc,unit_first,s.w]

theorem pull (s : IsPullback k d p f) [Fibration p] (h : Local p) : Local d := by
  have := relative p
  have : WeakEquivalence (unit p).left := h
  exact Universe.Split.weak_after_base_change s (change_square s) (unit_first p)
    (natural s) (unit_first d)

theorem local_family (p : E ⟶ B) [Fibration p] : Local (family p).hom := by
  have := fib p
  exact pull (square p) (on_image _)

theorem family_code {E B : Cubes.{u+1}} {p : E ⟶ B} (h : HasCode p) : HasCode (family p).hom :=
  (classified h).pull (square p)

end Reflect
end RSTT.Triangulated
