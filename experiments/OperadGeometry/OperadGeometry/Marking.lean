import OperadGeometry.Enriched

/-!
# Detecting the marked edges

A homotopy pullback gives a factorization up to homotopy. The base mapping
complex is discrete, so the factorization still lies over the required base
map. This suffices to recover the necessary equality of colors.
-/

namespace RSTT.OperadGeometry.Higher

open CategoryTheory Opposite HigherToposTheory MonoidalCategory
open RSTT.FinLifts
open RSTT.ClassifyingDiagram RSTT.ClassifyingDiagram.FinGeometry RSTT.Simplicial.Transfer.FinStar
open scoped _root_.Simplicial
noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits HomotopicalAlgebra SSet.modelCategoryQuillen
open CartesianMonoidalCategory

theorem rigid {K L : SSet.{0}} {T : Type} (x : Δ[0] ⟶ K) {f g : K ⟶ L}
    (h : SSet.Homotopy f g) (r : L ⟶ discrete T) : x ≫ f ≫ r = x ≫ g ≫ r := by
  let e : Δ[1] ⟶ K ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ x) (𝟙 _)
  have he₀ : SSet.stdSimplex.δ 1 ≫ e = x ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [e, Category.assoc, lift_fst, SSet.ι₀_fst, Category.comp_id]
      rw [← Category.assoc]
      exact (congrArg (· ≫ x) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
        (Category.id_comp _)
    · simp only [e, Category.assoc, lift_snd, SSet.ι₀_snd, Category.comp_id, SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      apply SSet.stdSimplex.ext
      intro i
      have ei := Subsingleton.elim (α := Fin 1) i 0
      subst i
      rfl
  have he₁ : SSet.stdSimplex.δ 0 ≫ e = x ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [e, Category.assoc, lift_fst, SSet.ι₁_fst, Category.comp_id]
      rw [← Category.assoc]
      exact (congrArg (· ≫ x) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
        (Category.id_comp _)
    · simp only [e, Category.assoc, lift_snd, SSet.ι₁_snd, Category.comp_id, SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      apply SSet.stdSimplex.ext
      intro i
      have ei := Subsingleton.elim (α := Fin 1) i 0
      subst i
      rfl
  have w : SSet.stdSimplex.δ 1 ≫ e ≫ h.h ≫ r = SSet.stdSimplex.δ 0 ≫ e ≫ h.h ≫ r := by
    apply SSet.yonedaEquiv.injective
    erw [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality]
    rfl
  rwa [← Category.assoc, he₀, ← Category.assoc (SSet.stdSimplex.δ 0), he₁,
    Category.assoc, Category.assoc x, ← Category.assoc SSet.ι₀, ← Category.assoc SSet.ι₁,
    SSet.Homotopy.h₀ h, SSet.Homotopy.h₁ h] at w

theorem over_discrete {P K : SSet.{0}} {S T : Type} {u : P ⟶ K} {v : P ⟶ discrete T}
    {a : K ⟶ discrete S} {b : discrete T ⟶ discrete S}
    [P.KanComplex] [K.KanComplex] [Fibration a]
    (sq : CommSq u v a b) (h : IsHomotopyCartesian u v a b)
    (w : Δ[0] ⟶ K) (t : Δ[0] ⟶ discrete T) (e : w ≫ a = t ≫ b) :
    ∃ z : Δ[0] ⟶ P, z ≫ v = t := by
  have : (discrete T).KanComplex := by unfold discrete; infer_instance
  have : (discrete S).KanComplex := by unfold discrete; infer_instance
  obtain ⟨j, _, ⟨hj⟩⟩ := (isHomotopyCartesian_iff_of_fibration sq).1 h
  refine ⟨pullback.lift w t e ≫ j, ?_⟩
  have k := rigid (pullback.lift w t e) hj (pullback.snd a b)
  rwa [Category.assoc j, pullback.lift_snd, Category.id_comp, pullback.lift_snd,
    ← Category.assoc] at k

variable {q : Prop} {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {X Y Z : ListObj q A}

theorem necessary {u : X ⟶ Y}
    (h : IsCartesianEdge (simplicialNerveFunctor.map (projection q A B))
      (coherentNerveEdgeOfPoint (arrow B u)).val) :
    push u.base X.color = Y.color := by
  let Z := direct X u.base
  let F := projection q A B
  have H := (isPCartesianEdge_coherentNerveEdgeOfPoint_iff F
    (localKan q A B) baseKan (localFib q A B) (arrow B u)).1 h (tag B Z)
  let w : Δ[0] ⟶ space B X Z := SSet.const (nerveEquiv.symm ⟨lift X u.allowed⟩)
  let t : Δ[0] ⟶ discrete (op (size Z) ⟶ op (size Y)) := SSet.const (𝟙 _)
  let := localKan q A B (tag B Z) (tag B Y)
  let := localKan q A B (tag B Z) (tag B X)
  let := localFib q A B (tag B Z) (tag B X)
  obtain ⟨z,hz⟩ := over_discrete (T := op (size Z) ⟶ op (size Y)) (S := op (size Z) ⟶ op (size X))
    (enrichedHomPostcompose_commSq F (tag B Z) (arrow B u)) H w t rfl
  have hz' := congrArg SSet.yonedaEquiv hz
  dsimp only [t] at hz'
  erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hz'
  let v : Y ⟶ Z := ((SSet.yonedaEquiv z).obj 0).val
  have hv : v.base = Based.id Y.arity :=
    congrArg (fun a : op (size Z) ⟶ op (size Y) => a.unop) hz'
  have hv' := v.bound
  rw [hv, push_id] at hv'
  exact le_antisymm u.bound hv'

theorem criterion (B : Type) [AddCommGroup B] (u : X ⟶ Y) :
    IsCocartesianEdge (p q A B) (liftEdge B u) ↔ push u.base X.color = Y.color := by
  refine ⟨fun h => necessary (B := B) ?_, cocartesian B⟩
  rw [HigherToposTheory.isCartesianEdge_iff_isCocartesianEdge_op]
  let f := SSet.opFunctor.map (simplicialNerveFunctor.map (projection q A B))
  have hpb : IsPullback (𝟙 _) f (p q A B) baseIso.hom :=
    IsPullback.of_horiz_isIso (show CommSq (𝟙 _) f (p q A B) baseIso.hom from
      ⟨Category.id_comp _⟩)
  apply isCocartesianEdge_of_isPullback hpb
  rwa [Category.comp_id]

end
end RSTT.OperadGeometry.Higher

/-!
## Markings and arities of the enriched nerve
-/

namespace RSTT.OperadGeometry.Higher

open CategoryTheory Opposite HigherToposTheory MonoidalCategory
open RSTT.FinLifts
open RSTT.ClassifyingDiagram RSTT.ClassifyingDiagram.FinGeometry RSTT.Simplicial.Transfer.FinStar
open scoped _root_.Simplicial
noncomputable section
set_option backward.isDefEq.respectTransparency false

open HigherToposTheory.NerveSimplices
open LeanFormalizations.Quasicategories (opEdgeMap)

variable {q : Prop} {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {X Y : ListObj q A}

/-- Every edge comes from an operation. Its higher labels start in degree
one of the mapping space, hence do not give further edges. -/
theorem edges (e : Δ[1] ⟶ total q A B) :
    ∃ (X Y : ListObj q A) (u : X ⟶ Y), liftEdge B u = e := by
  let ff := SSet.opEquivalence.fullyFaithfulFunctor
  let i := SSet.stdSimplex.opIso.{0} ⦋1⦌
  let d := ff.preimage (i.hom ≫ e)
  let Y := coherentNerveVertexEquiv (operators q A B)
    (SSet.yonedaEquiv (SSet.stdSimplex.δ 1 ≫ d))
  let X := coherentNerveVertexEquiv (operators q A B)
    (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ d))
  let t : CoherentNerveEdge Y X := ⟨d, rfl, rfl⟩
  let k : ComposableArrows (Hom B X Y) 0 := coherentNerveEdgeEquiv Y X t
  let u := (k.obj 0).val
  have he : coherentNerveEdgeOfPoint (arrow B u) = t := by
    apply (coherentNerveEdgeEquiv Y X).injective
    rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply]
    exact ComposableArrows.ext₀ rfl
  refine ⟨X,Y,u,?_⟩
  unfold liftEdge
  rw [he]
  exact (congrArg (i.inv ≫ ·) (ff.map_preimage (i.hom ≫ e))).trans (i.inv_hom_id_assoc _)

def markedTotal (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] : MarkedSSet.{0} where
  obj := total q A B
  marked := {e | InertEdge (e ≫ p q A B) ∧ IsCocartesianEdge (p q A B) e}
  const_mem := by
    intro x
    let := (SSet.innerFibration_iff _).2 (inner_p q A B)
    refine ⟨?_, (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const (p q A B) x)⟩
    rw [SSet.const_comp]
    exact FinLifts.base.const_mem _

def marked (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    markedTotal q A B ⟶ FinLifts.base := ⟨p q A B, fun he => he.1⟩

theorem marking (B : Type) [AddCommGroup B] (u : X ⟶ Y) :
    liftEdge B u ∈ (markedTotal q A B).marked ↔
      Inert u.base ∧ push u.base X.color = Y.color := by
  change InertEdge (liftEdge B u ≫ p q A B) ∧ IsCocartesianEdge _ _ ↔ _
  rw [over, inert_edge, criterion]

theorem assemble (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B]
    {n : ℕ} (xs : Fin n → Colors 1) (j : Fin n) :
    ∃ v : Δ[1] ⟶ total q A B,
      SSet.stdSimplex.δ 1 ≫ v = object B (gather q A xs) ∧
      SSet.stdSimplex.δ 0 ≫ v = object B (⟨1,xs j⟩ : ListObj q A) ∧
      v ≫ p q A B = edge (show (⟨n⟩ : Pointed.Size) ⟶ ⟨1⟩ from FinGeometry.projection j) ∧
      v ∈ (markedTotal q A B).marked := by
  obtain ⟨u,hu,hm⟩ := assemble_projection q A xs j
  refine ⟨liftEdge B u, source B u, target B u, ?_, (marking B u).2 ((marked_iff u).1 hm)⟩
  rw [over]
  exact congrArg (fun a : (⟨n⟩ : Pointed.Size) ⟶ ⟨1⟩ => edge a) hu

theorem not_left (q : Prop) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    ¬ LeanFormalizations.Quasicategories.leftFibrations (p q A B) := by
  intro h
  have e := LeanFormalizations.Quasicategories.isCocartesianEdge_of_leftFibrations
    _ h (liftEdge B (rise q A))
  have b := (criterion B _).1 ((isCocartesianEdge_iff_shared _ _).2 e)
  change push (.id 1) (0 : Colors 1) = (fun _ => (1 : ℤ)) at b
  rw [push_id] at b
  exact (by decide : (0 : ℤ) ≠ 1) (congrFun b 0)

theorem restricted (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    ¬ IsCocartesianFibration (p False A B) := by
  intro h
  let X : ListObj False A := ⟨2,0⟩
  let f : (⟨2⟩ : Pointed.Size) ⟶ ⟨1⟩ := fold
  obtain ⟨e,_,hproject,_⟩ := ((isCocartesianFibration_iff_shared _).1 h).2
    (object B X) (edge f) ((object_over B X).trans (edge_source _).symm)
  obtain ⟨Y,Z,u,rfl⟩ := edges e
  have hi : InertEdge (edge f) := by
    rw [← hproject, over, inert_edge]
    exact u.allowed.resolve_left id
  exact fold_not_inert ((inert_edge f).1 hi)

end
end RSTT.OperadGeometry.Higher
