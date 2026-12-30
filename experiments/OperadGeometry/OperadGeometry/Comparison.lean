import OperadGeometry.Operators
import OperadGeometry.Operations
import FinLifts.Classifying

/-!
# Restriction to the inert subcategory

Compare the inert-only operator category with the restriction of the
ordinary diagram, keeping track of the change in the base.
-/

namespace RSTT.OperadGeometry

open CategoryTheory Opposite HigherToposTheory HigherToposTheory.RelativeNerve
open scoped _root_.Simplicial
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

universe u
variable {C : Type u} [SmallCategory C] {F : C ⥤ Cat.{u,u}}

open CategoryTheory.Limits

variable {D : Type u} [SmallCategory D]

theorem comparison_reindex (F : C ⥤ Cat.{u,u}) (G : D ⥤ C) :
    nerveMap (Grothendieck.pre F G) ≫ (comparison F).hom =
      (comparison (G ⋙ F)).hom ≫ relativeNerveReindex G (F ⋙ nerveFunctor) := rfl

/-- A strict pullback after applying the ordinary nerve to the Grothendieck
construction and its reindexing. -/
theorem grothendieck_reindex (F : C ⥤ Cat.{u,u}) (G : D ⥤ C) :
    IsPullback (nerveMap (Grothendieck.pre F G)) (nerveMap (Grothendieck.forget (G ⋙ F)))
      (nerveMap (Grothendieck.forget F)) (nerveMap G) := by
  exact (isPullback_relativeNerveReindex G (F ⋙ nerveFunctor)).of_iso'
    (comparison (G ⋙ F)) (comparison F) (Iso.refl _) (Iso.refl _)
    (comparison_reindex F G).symm
    (by rw [Iso.refl_hom, Category.comp_id]; rfl)
    (by rw [Iso.refl_hom, Category.comp_id]; rfl) (by simp)

namespace Restricted

open RSTT.FinLifts RSTT.ClassifyingDiagram RSTT.ClassifyingDiagram.FinGeometry
open RSTT.Simplicial.Transfer.FinStar

structure Size where
  count : ℕ

instance : SmallCategory Size where
  Hom X Y := { f : Based X.count Y.count // Inert f }
  id _ := ⟨.id _, inert_id _⟩
  comp f g := ⟨f.val.seq g.val, f.property.comp g.property⟩
  id_comp _ := Subtype.ext (Based.left _)
  comp_id _ := Subtype.ext (Based.right _)
  assoc _ _ _ := Subtype.ext (Based.assoc _ _ _)

def inclusion : Size ⥤ Pointed.Size where
  obj X := ⟨X.count⟩
  map u := u.val
  map_id _ := rfl
  map_comp _ _ := rfl

variable {A : Type} [AddCommGroup A]

def restrict (A : Type) [AddCommGroup A] : ListObj False A ⥤ Size where
  obj X := ⟨X.arity⟩
  map u := ⟨u.base, u.allowed.resolve_left id⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def includeAll (A : Type) [AddCommGroup A] : ListObj False A ⥤ ListObj True A where
  obj X := ⟨X.arity,X.color⟩
  map {X Y} u := (⟨u.base,u.label,.inl trivial,u.bound⟩ :
    Op (⟨X.arity,X.color⟩ : ListObj True A) ⟨Y.arity,Y.color⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev family (A : Type) [AddCommGroup A] := inclusion ⋙ Palette.family A

def lower (A : Type) [AddCommGroup A] : Grothendieck (family A) ⥤ ListObj False A where
  obj x := ⟨x.base.count, fun i => (x.fiber i).weight⟩
  map u := (⟨u.base.val,fun j => (u.fiber j).label,.inr u.base.property,
    fun j => Change.le (u.fiber j)⟩ : Op _ _)
  map_id x := by
    refine Op.ext rfl ?_
    funext j
    change ((𝟙 x : Grothendieck.Hom x x).fiber j).label = 0
    rw [Grothendieck.id_fiber]
    exact Palette.eq_label _ _
  map_comp u v := by
    refine Op.ext rfl ?_
    funext j
    change ((u ≫ v).fiber j).label = _
    rw [Grothendieck.comp_fiber, Palette.comp_label, Palette.eq_label, zero_add]
    rfl

def full (A : Type) [AddCommGroup A] : (lower A).FullyFaithful where
  preimage {x y} u :=
    (⟨⟨u.base, u.allowed.resolve_left id⟩, fun j => ⟨u.label j,u.bound j⟩⟩ : Grothendieck.Hom x y)
  map_preimage _ := Op.ext rfl rfl
  preimage_map _ := by
    apply Grothendieck.ext _ _ rfl
    rw [eqToHom_refl, Category.id_comp]

def packed (X : ListObj False A) : Grothendieck (family A) :=
  ⟨⟨X.arity⟩,fun i => ⟨X.color i⟩⟩

def pack (A : Type) [AddCommGroup A] : ListObj False A ⥤ Grothendieck (family A) where
  obj := packed
  map {X Y} u := (full A).preimage (X := packed X) (Y := packed Y) u
  map_id X := (full A).preimage_id (X := packed X)
  map_comp {X Y Z} u v :=
    (full A).preimage_comp (X := packed X) (Y := packed Y) (Z := packed Z) u v

theorem list_inverse : pack A ⋙ lower A = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x => rfl) ?_
  intro x y f
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (full A).map_preimage (X := packed x) (Y := packed y) f

theorem total_inverse : lower A ⋙ pack A = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x => rfl) ?_
  intro x y f
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (full A).preimage_map f

def totalIso (A : Type) [AddCommGroup A] :
    nerve (ListObj False A) ≅ nerve (Grothendieck (family A)) where
  hom := nerveMap (pack A)
  inv := nerveMap (lower A)
  hom_inv_id := congrArg nerveMap list_inverse
  inv_hom_id := congrArg nerveMap total_inverse

def operators (A : Type) [AddCommGroup A] :
    nerve (ListObj False A) ≅ relativeNerve (family A ⋙ nerveFunctor) :=
  totalIso A ≪≫ comparison (family A)

theorem over (A : Type) [AddCommGroup A] :
    (operators A).hom ≫ relativeNerveProjection (family A ⋙ nerveFunctor) =
      nerveMap (restrict A) := rfl

theorem cocartesian (A : Type) [AddCommGroup A] :
    IsCocartesianFibration (nerveMap (restrict A)) :=
  OverIso.fibration (operators A) (over A)
    (relativeNerve_quasicategoryDiagram _ (quasi (family A))).1

/-- The inert-only projection is the base change of the all-maps projection. -/
theorem pullback (A : Type) [AddCommGroup A] :
    IsPullback (nerveMap (includeAll A)) (nerveMap (restrict A)) (p True A)
      (nerveMap inclusion) := by
  exact (grothendieck_reindex (Palette.family A) inclusion).of_iso'
    (totalIso A) (Operators.totalIso A) (Iso.refl _) (Iso.refl _)
    rfl (by rw [Iso.refl_hom, Category.comp_id]; rfl)
    (by rw [Iso.refl_hom, Category.comp_id]; rfl) (by simp)

theorem contrast (A : Type) [AddCommGroup A] :
    IsCocartesianFibration (nerveMap (restrict A)) ∧
      ¬ IsCocartesianFibration (nerveMap (restrict A) ≫ nerveMap inclusion) :=
  ⟨cocartesian A, FinLifts.restricted A⟩

end Restricted

end
end RSTT.OperadGeometry

/-!
## The original operators inside the enriched construction

The discrete inclusion keeps all operations and assigns zero higher labels.
It covers every object, so it transfers strict lifts of the walking
isomorphism. This gives Reedy fibrations of the associated Segal spaces.
-/

namespace RSTT.OperadGeometry.Higher

open CategoryTheory Opposite HigherToposTheory MonoidalCategory
open RSTT.FinLifts
open RSTT.ClassifyingDiagram RSTT.ClassifyingDiagram.FinGeometry RSTT.Simplicial.Transfer.FinStar
open scoped _root_.Simplicial
noncomputable section
set_option backward.isDefEq.respectTransparency false

open HigherToposTheory.NerveSimplices
open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp opEdgeMap_opEdgeMap_hom)
open LeanFormalizations.CompleteSegalSpaces
set_option maxRecDepth 4000

variable {q : Prop} {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {X Y Z : ListObj q A}

abbrev low (q : Prop) (A : Type) [AddCommGroup A] :=
  discreteSimplicialCategory (Cat.of (ListObj q A)ᵒᵖ)

def enrichHom (B : Type) [AddCommGroup B] (X Y : ListObj q A) :
    (dvertex (op Y) ⟶[SSet.{0}] dvertex (op X)) ⟶ space B X Y where
  app d := ↾fun u => constant B (show op Y ⟶ op X from u).unop d.unop.len
  naturality {d e} a := by
    apply ConcreteCategory.hom_ext
    intro u
    exact congrArg (fun v : op Y ⟶ op X => constant B v.unop e.unop.len)
      (discreteSimplicialHom_restrict (C := Cat.of (ListObj q A)ᵒᵖ)
        (x := dvertex (op Y)) (y := dvertex (op X)) a u)

def enrich (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    low q A ⟶ operators q A B where
  obj X := (show (ListObj q A)ᵒᵖ from X).unop
  map Y X := enrichHom B (show (ListObj q A)ᵒᵖ from X).unop (show (ListObj q A)ᵒᵖ from Y).unop
  map_id _ := rfl
  map_comp Z Y X := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro u
    refine Track.ext_chain (fun _ => rfl) ?_
    intro i j a
    let z : ListObj q A := (show (ListObj q A)ᵒᵖ from Z).unop
    let y : ListObj q A := (show (ListObj q A)ᵒᵖ from Y).unop
    let v : y ⟶ z := (show op z ⟶ op y from u.1).unop
    change (0 : Labels B z.arity) = push v.base (0 : Labels B y.arity) + 0
    rw [push_zero, zero_add]

theorem enrich_over (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    enrich q A B ≫ projection q A B =
      discreteSimplicialMap (FinLifts.forget q A).op.toCatHom := rfl

abbrev ordinary (q : Prop) (A : Type) [AddCommGroup A] :=
  Reversal.iso (ListObj q A) ≪≫ discreteSimplicialNerveIso (ListObj q A)ᵒᵖ

def includeOp (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    nerve (ListObj q A) ⟶ total q A B :=
  SSet.opFunctorCompOpFunctorIso.inv.app _ ≫
    SSet.opFunctor.map ((ordinary q A).hom ≫ simplicialNerveFunctor.map (enrich q A B))

theorem before_op (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    ((ordinary q A).hom ≫ simplicialNerveFunctor.map (enrich q A B)) ≫
      simplicialNerveFunctor.map (projection q A B) =
      SSet.opFunctor.map (FinLifts.p q A) ≫ reversal.hom := by
  simp only [ordinary, reversal, Iso.trans_hom, Category.assoc,
    ← CategoryTheory.Functor.map_comp, enrich_over, discreteSimplicialNerveIso_hom]
  rw [← nerveToDiscreteSimplicialNerve_naturality, ← Category.assoc, Reversal.square,
    Category.assoc]

theorem include_over (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    includeOp q A B ≫ p q A B = FinLifts.p q A := by
  unfold includeOp p baseIso
  rw [Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
    ← CategoryTheory.Functor.map_comp, before_op, Iso.trans_hom, Iso.app_hom,
    CategoryTheory.Functor.mapIso_hom, Iso.symm_hom, ← Category.assoc (SSet.opFunctor.map _),
    ← CategoryTheory.Functor.map_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (SSet.opFunctorCompOpFunctorIso.inv.naturality_assoc (FinLifts.p q A) _).symm.trans
    (by simp)

theorem include_edge (B : Type) [AddCommGroup B] (u : X ⟶ Y) :
    edge u ≫ includeOp q A B = liftEdge B u := by
  have h : opEdgeMap (edge u) ≫
      (ordinary q A).hom ≫ simplicialNerveFunctor.map (enrich q A B) =
      (coherentNerveEdgeOfPoint (arrow B u)).val := by
    rw [ordinary, Iso.trans_hom, ← Category.assoc, ← Category.assoc, Reversal.edge_op,
      discrete_edge]
    exact congrArg Subtype.val (coherentNerveEdgeOfPoint_map _ _)
  have h' : edge u ≫ SSet.opFunctorCompOpFunctorIso.inv.app _ =
      opEdgeMap (opEdgeMap (edge u)) := by
    erw [← cancel_mono (SSet.opFunctorCompOpFunctorIso.hom.app _),
      Category.assoc, Iso.inv_hom_id_app, Category.comp_id, opEdgeMap_opEdgeMap_hom]
  unfold includeOp liftEdge
  rw [← Category.assoc, h', ← h, opEdgeMap_comp]

theorem include_vertex (B : Type) [AddCommGroup B] (X : ListObj q A) :
    point X ≫ includeOp q A B = object B X := by
  rw [← edge_source (𝟙 X), Category.assoc, include_edge, source]

theorem preserves_marking (B : Type) [AddCommGroup B] (e : Δ[1] ⟶ nerve (ListObj q A)) :
    e ∈ (FinLifts.total q A).marked ↔ e ≫ includeOp q A B ∈ (markedTotal q A B).marked := by
  obtain ⟨X,Y,u,rfl⟩ := edge_exists e
  rw [include_edge, marking, marked_iff]

theorem isofibration (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    SSet.quasicategoryIsofibrations (p q A B) := by
  refine (SSet.quasicategoryIsofibrations_iff _).2
    ⟨(SSet.innerFibration_iff _).2 (inner_p q A B), ⟨?_⟩⟩
  intro x f sq
  obtain ⟨X,rfl⟩ := objects x
  have s : CommSq (point X) SSet.coherentIso.sourceInclusion (FinLifts.p q A) f := by
    constructor
    rw [← include_over q A B, ← Category.assoc, include_vertex]
    exact sq.w
  obtain ⟨r⟩ := (((SSet.quasicategoryIsofibrations_iff _).1
    (Classifying.isofibration q A)).2.sq_hasLift s).exists_lift
  refine CommSq.HasLift.mk' ⟨r.l ≫ includeOp q A B, ?_, ?_⟩
  · rw [← Category.assoc, r.fac_left, include_vertex]
  · rw [Category.assoc, include_over, r.fac_right]

theorem reedy (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    IsReedyFibration (coherentNerve.map (p q A B)) :=
  coherentNerve_isReedyFibration_of_quasicategoryIsofibrations (isofibration q A B)

theorem complete (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    IsCompleteSegalSpaceSpec (coherentNerve.obj (total q A B)) :=
  let _ := quasi_total q A B
  coherentNerve_completeSegal_conditions_of_quasicategory _
/-- Recover the edge test on row zero of the Reedy fibration. -/
theorem row_zero (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B]
    (e : Δ[1] ⟶ rowZero.obj (coherentNerve.obj (total q A B))) :
    IsCocartesianEdge (rowZero.map (coherentNerve.map (p q A B))) e ↔
    IsCocartesianEdge (p q A B) (e ≫ (coherentNerveCompRowZeroIso.app _).hom) := by
  let i := coherentNerveCompRowZeroIso.app (total q A B)
  let j := coherentNerveCompRowZeroIso.app (nerve Pointed.Size)
  let r := rowZero.map (coherentNerve.map (p q A B))
  have hs : i.hom ≫ p q A B = r ≫ j.hom :=
    (coherentNerveCompRowZeroIso.hom.naturality (p q A B)).symm
  have ht : i.inv ≫ r = p q A B ≫ j.inv :=
    (coherentNerveCompRowZeroIso.inv.naturality (p q A B)).symm
  constructor
  · intro h
    apply isCocartesianEdge_of_isPullback
      (IsPullback.of_horiz_isIso (show CommSq i.inv (p q A B) r j.inv from ⟨ht⟩))
    change IsCocartesianEdge r ((e ≫ i.hom) ≫ i.inv)
    rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · exact isCocartesianEdge_of_isPullback
      (IsPullback.of_horiz_isIso (show CommSq i.hom r (p q A B) j.hom from ⟨hs⟩)) _

theorem row_zero_criterion (B : Type) [AddCommGroup B] (u : X ⟶ Y) :
    IsCocartesianEdge (rowZero.map (coherentNerve.map (p q A B)))
      (liftEdge B u ≫ (coherentNerveCompRowZeroIso.app _).inv) ↔
      push u.base X.color = Y.color := by
  erw [row_zero, Category.assoc, Iso.inv_hom_id, Category.comp_id, criterion]


end
end RSTT.OperadGeometry.Higher
