import OperadGeometry.Classification
import FinLifts.Family

/-!
# The operadic marking over finite pointed sets

Use the all-maps operator example of FinLifts. Inert markings are a restriction
of the full coCartesian marking on the strict relative nerve.
-/

namespace RSTT.OperadGeometry.Operators

open CategoryTheory HigherToposTheory HigherToposTheory.RelativeNerve
open HigherToposTheory.NerveSimplices RSTT.FinLifts
open RSTT.ClassifyingDiagram RSTT.ClassifyingDiagram.FinGeometry RSTT.Simplicial.Transfer.FinStar
open scoped _root_.Simplicial
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [AddCommGroup A]

def packed (X : ListObj True A) : Palette.Gr A :=
  ⟨⟨X.arity⟩, fun i => ⟨X.color i⟩⟩

def pack (A : Type) [AddCommGroup A] : ListObj True A ⥤ Palette.Gr A where
  obj := packed
  map {X Y} u := (Palette.comparisonFull A).preimage (X := packed X) (Y := packed Y) u
  map_id X := (Palette.comparisonFull A).preimage_id (X := packed X)
  map_comp {X Y Z} u v :=
    (Palette.comparisonFull A).preimage_comp (X := packed X) (Y := packed Y) (Z := packed Z) u v

theorem list_inverse : pack A ⋙ Palette.compare A = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x => rfl) ?_
  intro x y f
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (Palette.comparisonFull A).map_preimage (X := packed x) (Y := packed y) f

theorem total_inverse : Palette.compare A ⋙ pack A = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x => rfl) ?_
  intro x y f
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (Palette.comparisonFull A).preimage_map f

def totalIso (A : Type) [AddCommGroup A] : nerve (ListObj True A) ≅ nerve (Palette.Gr A) where
  hom := nerveMap (pack A)
  inv := nerveMap (Palette.compare A)
  hom_inv_id := congrArg nerveMap list_inverse
  inv_hom_id := congrArg nerveMap total_inverse

abbrev diagram (A : Type) [AddCommGroup A] := Palette.family A ⋙ nerveFunctor
abbrev proj (A : Type) [AddCommGroup A] := relativeNerveProjection (diagram A)

def operators (A : Type) [AddCommGroup A] : nerve (ListObj True A) ≅ relativeNerve (diagram A) :=
  totalIso A ≪≫ comparison (Palette.family A)

theorem over (A : Type) [AddCommGroup A] : (operators A).hom ≫ proj A = p True A := rfl

theorem cocartesian (e : Δ[1] ⟶ nerve (ListObj True A)) :
    IsCocartesianEdge (p True A) e ↔ IsCocartesianEdge (proj A) (e ≫ (operators A).hom) :=
  OverIso.cocartesian _ (over A) _

variable {X Y : ListObj True A}

/-- The abstract target-equivalence test computes to equality of the weights. -/
theorem target (u : X ⟶ Y) :
    IsEquivalenceInTarget (edge u ≫ (operators A).hom) ↔ push u.base X.color = Y.color :=
  ((relativeNerve_quasicategoryDiagram _ (quasi (Palette.family A))).2.1 _).symm.trans
    ((cocartesian (edge u)).symm.trans (cocart u))

/-- Natural marking restricted to the inert base edges. -/
def relativeMarked (A : Type) [AddCommGroup A] : MarkedSSet.{0} where
  obj := relativeNerve (diagram A)
  marked := {e | InertEdge (e ≫ proj A) ∧ IsCocartesianEdge (proj A) e}
  const_mem := by
    intro x
    constructor
    · rw [SSet.const_comp]
      exact base.const_mem _
    · apply (OverIso.cocartesian (operators A).symm (OverIso.inverse _ (over A)) _).2
      rw [SSet.const_comp]
      exact ((total True A).const_mem _).2

theorem marking (e : Δ[1] ⟶ nerve (ListObj True A)) :
    e ∈ (total True A).marked ↔ e ≫ (operators A).hom ∈ (relativeMarked A).marked := by
  change InertEdge _ ∧ _ ↔ InertEdge ((e ≫ (operators A).hom) ≫ proj A) ∧ _
  rw [Category.assoc, over, cocartesian]

def markedIso (A : Type) [AddCommGroup A] : total True A ≅ relativeMarked A where
  hom := ⟨(operators A).hom, fun {e} he => (marking e).1 he⟩
  inv := ⟨(operators A).inv, fun {e} he => (marking _).2 (by
    change (e ≫ (operators A).inv) ≫ (operators A).hom ∈ (relativeMarked A).marked
    rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id])⟩
  hom_inv_id := MarkedSSet.Hom.ext (operators A).hom_inv_id
  inv_hom_id := MarkedSSet.Hom.ext (operators A).inv_hom_id

/-- The isomorphism commutes strictly with the marked projections. -/
def markedOver (A : Type) [AddCommGroup A] :
    Over.mk (marked True A) ≅
      Over.mk (show relativeMarked A ⟶ base from ⟨proj A, fun he => he.1⟩) :=
  Over.isoMk (markedIso A) (MarkedSSet.Hom.ext (over A))

/-- The chosen cocartesian lift goes to Mathlib's identity-on-fibers lift. -/
theorem canonical {m : ℕ} (X : ListObj True A) (f : Based X.arity m) :
    edge (lift X (f := f) (.inl trivial)) ≫ (operators A).hom =
    edge ((packed X).toTransport (c := ⟨m⟩) f) ≫ (comparison (Palette.family A)).hom := by
  change edge _ ≫ nerveMap (pack A) ≫ _ = _
  rw [← Category.assoc, edge_map]
  rfl

theorem inert_iff {m : ℕ} (X : ListObj True A) (f : Based X.arity m) :
    edge ((packed X).toTransport (c := ⟨m⟩) f) ≫ (comparison (Palette.family A)).hom ∈
      (relativeMarked A).marked ↔ Inert f := by
  rw [← canonical, ← marking, marked_iff]
  exact and_iff_left rfl

end
end RSTT.OperadGeometry.Operators
