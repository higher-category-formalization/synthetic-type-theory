import OperadGeometry.Tracks
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter2.EnrichedCartesianSquares
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion

/-!
# The enriched operator category over the opposite of finite pointed sets

Use the opposite orientation so that HCFP's Cartesian edge test applies
to the distinguished lifts by precomposition in the original orientation.
-/

namespace RSTT.OperadGeometry.Higher

open CategoryTheory Opposite HigherToposTheory MonoidalCategory
open RSTT.FinLifts
open RSTT.ClassifyingDiagram RSTT.ClassifyingDiagram.FinGeometry RSTT.Simplicial.Transfer.FinStar
open scoped _root_.Simplicial
noncomputable section
set_option backward.isDefEq.respectTransparency false

open HomotopicalAlgebra SSet.modelCategoryQuillen

variable {q : Prop} {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {W X Y Z : ListObj q A} {n : ℕ}

def vertex (B : Type) [AddCommGroup B] (u : X ⟶ Y) :
    𝟙_ SSet.{0} ⟶ space B X Y where
  app d := ↾fun _ => constant B u d.unop.len
  naturality _ _ _ := rfl

def join (B : Type) [AddCommGroup B] (X Y Z : ListObj q A) :
    space B Y Z ⊗ space B X Y ⟶ space B X Z where
  app d := ↾fun t => pair (n := d.unop.len) t.2 t.1
  naturality _ _ _ := rfl

/-- Opposite enriched category. The hom from Y to X is the space of
operators from X to Y. -/
@[instance_reducible]
def enrichment (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    EnrichedCategory SSet.{0} (ListObj q A) where
  Hom Y X := space B X Y
  id X := vertex B (𝟙 X)
  comp Z Y X := join B X Y Z
  id_comp Y X := by
    apply NatTrans.ext
    funext d
    exact ConcreteCategory.hom_ext _ _ fun u => pair_id (n := d.unop.len) u
  comp_id Y X := by
    apply NatTrans.ext
    funext d
    exact ConcreteCategory.hom_ext _ _ fun u => id_pair (n := d.unop.len) u
  assoc Z Y X W := by
    apply NatTrans.ext
    funext d
    exact ConcreteCategory.hom_ext _ _ fun t =>
      (pair_assoc (n := d.unop.len) t.2.2 t.2.1 t.1).symm

def operators (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    SmallSimplicialCategory.{0} :=
  letI := enrichment q A B
  EnrichedCat.of SSet.{0} (ListObj q A)

abbrev base := discreteSimplicialCategory (Cat.of Pointed.Sizeᵒᵖ)

abbrev discrete (T : Type) : SSet.{0} :=
  (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj T

def forget (B : Type) [AddCommGroup B] (X Y : ListObj q A) :
    space B X Y ⟶ discrete (Based X.arity Y.arity) where
  app _ := ↾fun t => (t.obj 0).val.base
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro t
    exact congrArg Op.base (t.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0)))).same.symm

abbrev size (X : ListObj q A) : Pointed.Size := ⟨X.arity⟩

def opposite (X Y : ListObj q A) :
    discrete (Based X.arity Y.arity) ⟶ discrete (op (size Y) ⟶ op (size X)) where
  app _ := ↾fun f => (show size X ⟶ size Y from f).op
  naturality _ _ _ := rfl

def projection (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    operators q A B ⟶ base where
  obj X := op (⟨(show ListObj q A from X).arity⟩ : Pointed.Size)
  map Y X := forget B X Y ≫ opposite X Y
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- A Kan complex over a constant simplicial set is a Kan fibration. -/
theorem to_discrete {K : SSet.{0}} [K.KanComplex] {T : Type} (p : K ⟶ discrete T) :
    Fibration p := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro D E i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  constructor
  intro f g sq
  obtain ⟨w,hw⟩ := SSet.KanComplex.hornFilling f
  refine ⟨⟨⟨w,hw.symm,?_⟩⟩⟩
  obtain ⟨j,hj⟩ := exists_ne i
  have h := congrArg (SSet.horn.ι i j hj ≫ ·) sq.w
  rw [hw, Category.assoc Λ[n + 1, i].ι, SSet.horn.ι_ι_assoc, SSet.horn.ι_ι_assoc] at h
  apply SSet.yonedaEquiv.injective
  have hh := congrArg SSet.yonedaEquiv h
  erw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality] at hh
  exact hh

variable (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B]

theorem localKan (X Y : operators q A B) : (X ⟶[SSet.{0}] Y).KanComplex :=
  kan B Y X

theorem baseKan (X Y : base) : (X ⟶[SSet.{0}] Y).KanComplex := by
  change (discrete ((show Pointed.Sizeᵒᵖ from X) ⟶ (show Pointed.Sizeᵒᵖ from Y))).KanComplex
  unfold discrete
  infer_instance

theorem localFib (X Y : operators q A B) : Fibration ((projection q A B).map X Y) := by
  let := kan B (show ListObj q A from Y) (show ListObj q A from X)
  exact to_discrete (forget B Y X ≫ opposite Y X)

theorem inner :
    (simplicialNerveFunctor.obj (operators q A B)).Quasicategory ∧
    (simplicialNerveFunctor.obj base).Quasicategory ∧
    SSet.InnerFibration (simplicialNerveFunctor.map (projection q A B)) :=
  simplicialNerveMap_innerFibration_between_quasicategories _ (localKan q A B)
    baseKan (localFib q A B)

end
end RSTT.OperadGeometry.Higher

/-!
## Cocartesian lifts with nondiscrete operation spaces

The test is Cartesian in the opposite orientation. It uses a strict pullback
of Kan complexes, where the vertical maps are fibrations. The equality of
colors ensures a unique factorization on the ordinary operations, and
whiskering carries the entire group of loops by the identity.
-/

namespace RSTT.OperadGeometry.Higher

open CategoryTheory Opposite HigherToposTheory MonoidalCategory
open RSTT.FinLifts
open RSTT.ClassifyingDiagram RSTT.ClassifyingDiagram.FinGeometry RSTT.Simplicial.Transfer.FinStar
open scoped _root_.Simplicial
noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits HomotopicalAlgebra SSet.modelCategoryQuillen

variable {q : Prop} {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {X Y Z : ListObj q A} {n : ℕ}

theorem at_zero (x : ComposableArrows (Hom B X Y) n) (i : Fin (n+1)) :
    (x.obj 0).val = (x.obj i).val :=
  (x.map (homOfLE (Fin.zero_le i))).same

/-- Preserve every label in a chain while changing its underlying operation. -/
def retag (x : ComposableArrows (Hom B X Z) n) (v : Y ⟶ Z) :
    ComposableArrows (Hom B Y Z) n where
  obj _ := ⟨v⟩
  map f := ⟨(x.map f).label, rfl⟩
  map_id i := Track.Cell.ext (by change (x.map (𝟙 i)).label = 0; rw [x.map_id]; rfl)
  map_comp f g := Track.Cell.ext (by
    change (x.map (f ≫ g)).label = (x.map f).label + (x.map g).label
    rw [x.map_comp, Track.comp_label])

def whisker (u : X ⟶ Y) (v : ComposableArrows (Hom B Y Z) n) :=
  pair (constant B u n) v

theorem whisker_label (u : X ⟶ Y) (v : ComposableArrows (Hom B Y Z) n)
    {i j : Fin (n+1)} (f : i ⟶ j) :
    ((whisker u v).map f).label = (v.map f).label := by
  change push _ (0 : Labels B Y.arity) + (v.map f).label = _
  rw [push_zero, zero_add]

theorem unique {u : X ⟶ Y} (h : push u.base X.color = Y.color)
    (v w : ComposableArrows (Hom B Y Z) n)
    (h₁ : whisker u v = whisker u w) (h₂ : (v.obj 0).val.base = (w.obj 0).val.base) :
    v = w := by
  have hvw : u ≫ (v.obj 0).val = u ≫ (w.obj 0).val :=
    congrArg (fun x : ComposableArrows (Hom B X Z) n => (x.obj 0).val) h₁
  have hz : (v.obj 0).val = (w.obj 0).val :=
    (universal h Z (v.obj 0).val.base (u ≫ (v.obj 0).val) rfl).unique
      ⟨rfl, rfl⟩ ⟨h₂.symm, hvw.symm⟩
  refine Track.ext_chain (fun i => (at_zero v i).symm.trans (hz.trans (at_zero w i))) ?_
  intro i j f
  rw [← whisker_label u v, h₁, whisker_label]

theorem factor {u : X ⟶ Y} (h : push u.base X.color = Y.color)
    (w : ComposableArrows (Hom B X Z) n) (g : Based Y.arity Z.arity)
    (e : (w.obj 0).val.base = u.base.seq g) :
    ∃ v : ComposableArrows (Hom B Y Z) n, whisker u v = w ∧ (v.obj 0).val.base = g := by
  obtain ⟨v, ⟨hv, hw⟩, _⟩ := universal h Z g (w.obj 0).val e.symm
  refine ⟨retag w v, ?_, hv⟩
  refine Track.ext_chain (fun i => hw.trans (at_zero w i)) ?_
  intro i j f
  rw [whisker_label]
  rfl

abbrev tag (B : Type) [AddCommGroup B] (X : ListObj q A) : operators q A B := X

abbrev arrow (B : Type) [AddCommGroup B] (u : X ⟶ Y) :
    𝟙_ SSet.{0} ⟶ (tag B Y ⟶[SSet.{0}] tag B X) :=
  vertex B u

theorem pullback (B : Type) [AddCommGroup B] {u : X ⟶ Y}
    (h : push u.base X.color = Y.color) (Z : ListObj q A) :
    IsPullback (enrichedHomPostcompose (tag B Z) (arrow B u))
      ((projection q A B).map (tag B Z) (tag B Y))
      ((projection q A B).map (tag B Z) (tag B X))
      (enrichedHomPostcompose ((projection q A B).obj (tag B Z))
        (arrow B u ≫ (projection q A B).map (tag B Y) (tag B X))) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩
  · rintro v w ⟨h₁,h₂⟩
    exact unique (n := d.unop.len) (B := B) (Z := Z) h v w h₁
      (congrArg (fun a : op (size Z) ⟶ op (size Y) => a.unop) h₂)
  · intro w g e
    obtain ⟨v,hv,hg⟩ := factor (n := d.unop.len) (B := B) (Z := Z) h w
      (show op (size Z) ⟶ op (size Y) from g).unop
      (congrArg (fun a : op (size Z) ⟶ op (size X) => a.unop) e)
    exact ⟨v,hv,congrArg (fun a : size Y ⟶ size Z => a.op) hg⟩

/-- The edge of the enriched nerve itself meets the HCFP Cartesian test. -/
theorem cartesian (B : Type) [AddCommGroup B] {u : X ⟶ Y}
    (h : push u.base X.color = Y.color) :
    IsCartesianEdge (simplicialNerveFunctor.map (projection q A B))
      (coherentNerveEdgeOfPoint (arrow B u)).val := by
  apply (isPCartesianEdge_coherentNerveEdgeOfPoint_iff (projection q A B)
    (localKan q A B) baseKan (localFib q A B) (arrow B u)).2
  intro Z
  let := localFib q A B Z (tag B X)
  exact isHomotopyCartesian_of_isPullback (pullback B h Z)

end
end RSTT.OperadGeometry.Higher

/-!
## The covariant orientation

Identify the base with the ordinary nerve of finite pointed sets. Track the
actual base edge of the enriched lift through this identification.
-/

namespace RSTT.OperadGeometry.Higher

open CategoryTheory Opposite HigherToposTheory MonoidalCategory
open RSTT.FinLifts
open RSTT.ClassifyingDiagram RSTT.ClassifyingDiagram.FinGeometry RSTT.Simplicial.Transfer.FinStar
open scoped _root_.Simplicial
noncomputable section
set_option backward.isDefEq.respectTransparency false

open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp opEdgeMap_opEdgeMap_hom)
open HigherToposTheory.NerveSimplices
set_option maxRecDepth 4000

abbrev index := simplicialNerveFunctor.obj base

def reversal : (nerve Pointed.Size).op ≅ index :=
  Reversal.iso Pointed.Size ≪≫ discreteSimplicialNerveIso Pointed.Sizeᵒᵖ

def baseIso : index.op ≅ nerve Pointed.Size :=
  SSet.opFunctor.mapIso reversal.symm ≪≫ SSet.opFunctorCompOpFunctorIso.app _

variable {q : Prop} {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {X Y Z : ListObj q A}

def total (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :=
  (simplicialNerveFunctor.obj (operators q A B)).op

def p (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    total q A B ⟶ nerve Pointed.Size :=
  SSet.opFunctor.map (simplicialNerveFunctor.map (projection q A B)) ≫ baseIso.hom

def liftEdge (B : Type) [AddCommGroup B] (u : X ⟶ Y) : Δ[1] ⟶ total q A B :=
  opEdgeMap (coherentNerveEdgeOfPoint (arrow B u)).val

theorem cocartesian (B : Type) [AddCommGroup B] {u : X ⟶ Y}
    (h : push u.base X.color = Y.color) :
    IsCocartesianEdge (p q A B) (liftEdge B u) := by
  let f := SSet.opFunctor.map (simplicialNerveFunctor.map (projection q A B))
  have hpb : IsPullback (𝟙 _) (p q A B) f baseIso.inv :=
    IsPullback.of_horiz_isIso (show CommSq (𝟙 _) (p q A B) f baseIso.inv from
      ⟨by change 𝟙 _ ≫ f = (f ≫ baseIso.hom) ≫ _; simp⟩)
  apply isCocartesianEdge_of_isPullback hpb
  rw [Category.comp_id]
  exact (HigherToposTheory.isCartesianEdge_iff_isCocartesianEdge_op _ _).1 (cartesian B h)

section Discrete
variable {D : Type} [SmallCategory D]

abbrev dvertex (x : D) : discreteSimplicialCategory (Cat.of D) := x

def dpoint {x y : D} (f : x ⟶ y) :
    𝟙_ SSet.{0} ⟶ (dvertex x ⟶[SSet.{0}] dvertex y) where
  app _ := ↾fun _ => f
  naturality _ _ a := ConcreteCategory.hom_ext _ _ fun _ =>
    (discreteSimplicialHom_restrict (C := Cat.of D) (x := dvertex x) (y := dvertex y) a f).symm

theorem discrete_edge {x y : D} (f : x ⟶ y) :
    edge f ≫ (discreteSimplicialNerveIso _).hom =
      (coherentNerveEdgeOfPoint (dpoint f)).val := by
  have hf : SSet.yonedaEquiv (edge f) = ComposableArrows.mk₁ f :=
    SSet.yonedaEquiv.apply_symm_apply _
  let a : CoherentNerveEdge (dvertex x) (dvertex y) :=
    ⟨edge f ≫ (discreteSimplicialNerveIso _).hom, by
      rw [coherentNerveEdge_source, coherentNerveEdge_target, SSet.yonedaEquiv_comp, hf]
      exact ⟨rfl,rfl⟩⟩
  suffices a = coherentNerveEdgeOfPoint (dpoint f) from congrArg Subtype.val this
  apply (coherentNerveEdgeEquiv _ _).injective
  rw [coherentNerveEdgeEquiv_apply, coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply]
  apply congrArg (SSet.unitHomEquiv _)
  dsimp only [a]
  generalize_proofs e₁ e₂
  revert e₁ e₂
  rw [SSet.yonedaEquiv_comp, hf]
  intro e₁ e₂
  rfl

end Discrete

theorem over (B : Type) [AddCommGroup B] (u : X ⟶ Y) :
    liftEdge B u ≫ p q A B = edge (show size X ⟶ size Y from u.base) := by
  let f : size X ⟶ size Y := u.base
  have h : (coherentNerveEdgeOfPoint (arrow B u)).val ≫
      simplicialNerveFunctor.map (projection q A B) = opEdgeMap (edge f) ≫ reversal.hom := by
    rw [reversal, Iso.trans_hom, ← Category.assoc, Reversal.edge_op, discrete_edge]
    exact congrArg Subtype.val (coherentNerveEdgeOfPoint_map _ _)
  unfold p liftEdge
  rw [← Category.assoc, ← opEdgeMap_comp, h, opEdgeMap_comp, Category.assoc]
  change _ ≫ SSet.opFunctor.map reversal.hom ≫ SSet.opFunctor.map reversal.inv ≫ _ = _
  rw [← Category.assoc (SSet.opFunctor.map reversal.hom), ← CategoryTheory.Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact opEdgeMap_opEdgeMap_hom _

end
end RSTT.OperadGeometry.Higher

/-!
## Lifts in the enriched operator nerve

A source vertex is arbitrary. Inert lifts exist in both variants, and
the all-maps variant gives a coCartesian fibration.
-/

namespace RSTT.OperadGeometry.Higher

open CategoryTheory Opposite HigherToposTheory MonoidalCategory
open RSTT.FinLifts
open RSTT.ClassifyingDiagram RSTT.ClassifyingDiagram.FinGeometry RSTT.Simplicial.Transfer.FinStar
open scoped _root_.Simplicial
noncomputable section
set_option backward.isDefEq.respectTransparency false

open LeanFormalizations.Quasicategories (opVertexMap opEdgeMap_endpoint
  innerFibrations_iff_op_innerFibrations)
open HigherToposTheory.NerveSimplices

variable {q : Prop} {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {X Y : ListObj q A}

theorem inner_p (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    SSet.innerFibrations (p q A B) :=
  SSet.innerFibrations.comp_mem _ _
    ((innerFibrations_iff_op_innerFibrations _).1
      ((SSet.innerFibration_iff _).1 (inner q A B).2.2))
    (SSet.innerFibrations.of_isIso _)

theorem quasi_total (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    (total q A B).Quasicategory :=
  let _ := (inner q A B).1
  quasicategory_op

def object (B : Type) [AddCommGroup B] (X : ListObj q A) : Δ[0] ⟶ total q A B :=
  opVertexMap (SSet.yonedaEquiv.symm
    ((coherentNerveVertexEquiv (operators q A B)).symm (tag B X)))

theorem objects (x : Δ[0] ⟶ total q A B) :
    ∃ X : ListObj q A, object B X = x := by
  let f := SSet.opEquivalence.fullyFaithfulFunctor
  let i := SSet.stdSimplex.opIso.{0} ⦋0⦌
  let v := f.preimage (i.hom ≫ x)
  refine ⟨coherentNerveVertexEquiv (operators q A B) (SSet.yonedaEquiv v), ?_⟩
  unfold object tag
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact (congrArg (i.inv ≫ ·) (f.map_preimage (i.hom ≫ x))).trans (i.inv_hom_id_assoc _)

theorem source (B : Type) [AddCommGroup B] (u : X ⟶ Y) :
    SSet.stdSimplex.δ 1 ≫ liftEdge B u = object B X := by
  rw [liftEdge, opEdgeMap_endpoint, object]
  apply congrArg opVertexMap
  exact (SSet.yonedaEquiv.eq_symm_apply).2
    (((coherentNerveVertexEquiv _).eq_symm_apply).2 (coherentNerveEdgeOfPoint (arrow B u)).property.2)

theorem target (B : Type) [AddCommGroup B] (u : X ⟶ Y) :
    SSet.stdSimplex.δ 0 ≫ liftEdge B u = object B Y := by
  rw [liftEdge, opEdgeMap_endpoint, object]
  apply congrArg opVertexMap
  exact (SSet.yonedaEquiv.eq_symm_apply).2
    (((coherentNerveVertexEquiv _).eq_symm_apply).2 (coherentNerveEdgeOfPoint (arrow B u)).property.1)

theorem object_over (B : Type) [AddCommGroup B] (X : ListObj q A) :
    object B X ≫ p q A B = point (size X) := by
  rw [← source B (𝟙 X), Category.assoc, over, edge_source]

/-- Existence of lifts, with the actual edge in the ordinary base nerve. -/
theorem lifts (x : Δ[0] ⟶ total q A B) (e : Δ[1] ⟶ nerve Pointed.Size)
    (he : q ∨ InertEdge e) (hx : x ≫ p q A B = SSet.stdSimplex.δ 1 ≫ e) :
    ∃ v : Δ[1] ⟶ total q A B,
      SSet.stdSimplex.δ 1 ≫ v = x ∧ v ≫ p q A B = e ∧ IsCocartesianEdge (p q A B) v := by
  obtain ⟨X, rfl⟩ := objects x
  obtain ⟨a,b,f,rfl⟩ := edge_exists e
  obtain rfl : size X = a :=
    point_injective ((object_over B X).symm.trans (hx.trans (edge_source _)))
  let u := lift X (f := f) (he.imp_right (inert_edge f).1)
  exact ⟨liftEdge B u, source B u, over B u, cocartesian B rfl⟩

theorem everywhere (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    IsCocartesianFibration (p True A B) := by
  rw [isCocartesianFibration_iff_shared]
  refine ⟨inner_p _ _ _, fun x e hx => ?_⟩
  obtain ⟨v, hv, he, h⟩ := lifts x e (.inl trivial) hx
  exact ⟨v, hv, he, (isCocartesianEdge_iff_shared _ _).1 h⟩

end
end RSTT.OperadGeometry.Higher
