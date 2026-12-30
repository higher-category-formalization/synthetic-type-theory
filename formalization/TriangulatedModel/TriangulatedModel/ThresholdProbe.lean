module

public import TriangulatedModel.ThresholdFamily
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Square
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.ConcreteCategory.Elementwise
public import Mathlib.CategoryTheory.Types.Basic

@[expose] public section
/-! A7 plus a colimit condition for selecting an entire branch.
This is a result about ordinary categories and Type-valued probes.
It also applies to probes of components whenever these satisfy
the explicit functorial and colimit hypotheses. -/

open CategoryTheory Limits
namespace RSTT.Threshold
universe u v w

theorem union {O A B D : Type u} {l : O ⟶ A} {r : O ⟶ B} {i : A ⟶ D} {j : B ⟶ D}
    (s : IsPushout l r i j) (d : D) :
    (∃ a, i a = d) ∨ ∃ b, j b = d := by
  let covers := fun x : D => (∃ a, i a = x) ∨ ∃ b, j b = x
  let f : D ⟶ ULift.{u} Prop := ↾fun x => ULift.up (covers x)
  let g : D ⟶ ULift.{u} Prop := ↾fun _ => ULift.up True
  have e : f = g := by
    apply s.hom_ext
    · ext a
      exact iff_true_intro (show covers (i a) from Or.inl ⟨a,rfl⟩)
    · ext b
      exact iff_true_intro (show covers (j b) from Or.inr ⟨b,rfl⟩)
  have h : covers d = True := congrArg ULift.down (ConcreteCategory.congr_hom e d)
  exact of_eq_true h

variable {C : Type w} [Category.{v} C]

/-- The simplex probe is a retract of the cube probe. A right
adjoint to the cube probe supplies preservation of pushouts. -/
structure Probe (C : Type w) [Category.{v} C] where
  simplex : C ⥤ Type u
  cube : C ⥤ Type u
  up : simplex ⟶ cube
  down : cube ⟶ simplex
  retract : up ≫ down = 𝟙 simplex
  right : Type u ⥤ C
  tiny : cube ⊣ right

structure Reflection (C : Type w) [Category.{v} C] where
  R : C ⥤ C
  unit : 𝟭 C ⟶ R
  universal : ∀ X Y, Function.Bijective (fun f : R.obj X ⟶ R.obj Y => unit.app X ≫ f)

namespace Probe
variable (P : Probe.{u} C) (S : Reflection C)

def Stable := ∀ X, IsIso (P.simplex.map (S.unit.app X))

def LocalEquivalence {X Y : C} (m : X ⟶ Y) :=
  ∀ Z, Function.Bijective (fun g : Y ⟶ S.R.obj Z => m ≫ g)

theorem reflected {X Y : C} (m : X ⟶ Y) (h : LocalEquivalence S m) :
    IsIso (S.R.map m) := by
  obtain ⟨a,ea⟩ := (h X).surjective (S.unit.app X)
  obtain ⟨b,eb⟩ := (S.universal Y X).surjective a
  change m ≫ a = S.unit.app X at ea
  change S.unit.app Y ≫ b = a at eb
  have e : m ≫ S.unit.app Y = S.unit.app X ≫ S.R.map m := S.unit.naturality m
  refine ⟨b,(S.universal X X).injective ?_,(S.universal Y Y).injective ((h Y).injective ?_)⟩
  · rw [← Category.assoc,← e,Category.assoc,eb,ea,Category.comp_id]
  · change m ≫ S.unit.app Y ≫ b ≫ S.R.map m = m ≫ S.unit.app Y ≫ 𝟙 _
    rw [← Category.assoc (S.unit.app Y),eb,← Category.assoc,ea,Category.comp_id,e]

theorem simplex_iso (h : P.Stable S) {X Y : C} (m : X ⟶ Y)
    (l : LocalEquivalence S m) : IsIso (P.simplex.map m) := by
  have e : m ≫ S.unit.app Y = S.unit.app X ≫ S.R.map m := S.unit.naturality m
  have := h X
  have := h Y
  have := reflected S m l
  exact IsIso.of_isIso_fac_right
    (((P.simplex.map_comp m _).symm.trans (congrArg P.simplex.map e)).trans (P.simplex.map_comp _ _))

theorem select {O A B D : C} {l : O ⟶ A} {r : O ⟶ B} {i : A ⟶ D} {j : B ⟶ D}
    (s : IsPushout l r i j) (d : P.simplex.obj D) :
    (∃ a, P.simplex.map i a = d) ∨ ∃ b, P.simplex.map j b = d := by
  have := P.tiny.isLeftAdjoint
  have e : P.down.app D (P.up.app D d) = d :=
    ConcreteCategory.congr_hom (NatTrans.congr_app P.retract D) d
  rcases union (s.map P.cube) (P.up.app D d) with ⟨a,h⟩|⟨b,h⟩
  · left
    refine ⟨P.down.app A a,?_⟩
    exact (ConcreteCategory.congr_hom (P.down.naturality i).symm a).trans
      ((congrArg (P.down.app D) h).trans e)
  · right
    refine ⟨P.down.app B b,?_⟩
    exact (ConcreteCategory.congr_hom (P.down.naturality j).symm b).trans
      ((congrArg (P.down.app D) h).trans e)

theorem branches (h : P.Stable S) {O A B D X : C}
    {l : O ⟶ A} {r : O ⟶ B} {i : A ⟶ D} {j : B ⟶ D}
    (s : IsPushout l r i j) (m : D ⟶ X) (e : LocalEquivalence S m) (x : P.simplex.obj X) :
    (∃ a, P.simplex.map (i ≫ m) a = x) ∨ (∃ b, P.simplex.map (j ≫ m) b = x) := by
  obtain ⟨d,hd⟩ := ((isIso_iff_bijective _).mp (P.simplex_iso S h m e)).surjective x
  rcases P.select s d with ⟨a,rfl⟩|⟨b,rfl⟩
  · exact Or.inl ⟨a,by rw [Functor.map_comp]; exact hd⟩
  · exact Or.inr ⟨b,by rw [Functor.map_comp]; exact hd⟩

end Probe
end RSTT.Threshold
end
