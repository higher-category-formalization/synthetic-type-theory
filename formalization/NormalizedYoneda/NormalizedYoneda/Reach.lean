import NormalizedYoneda.Return

/-! Every point of the endomorphism fiber can be reached from the
identity by transport in the target variable. -/
open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial
namespace RSTT.NormalizedYoneda
open TwistedTransfer TwistedTransfer.Laws RSTT.Simplicial Corepresentation
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
open SSet HigherToposTheory.WeakExponentialLimit RSTT.Simplicial.SpaceBridge
open NaturalYoneda (P small up eval)
variable (A : SSet.{u})

open AugmentedSimplexCategory
private def repeatSource : twistedArrowOrdinal.obj ⦋1⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.σ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2)

section
variable {X : SSet.{u}} (b : (twistedArrow X) _⦋0⦌)

def toward : (Δ[1] : SSet.{u}) ⟶ twistedArrow X :=
  SSet.yonedaEquiv.symm (X.map repeatSource.op b)

theorem toward_start :
    stdSimplex.δ (1 : Fin 2) ≫ toward b = SSet.const b := by
  apply SSet.yonedaEquiv.injective
  rw [CosimplicialObject.δ, ← SSet.yonedaEquiv_naturality,toward,
      Equiv.apply_symm_apply,SSet.yonedaEquiv_const]
  change X.map (twistedArrowOrdinal.map (SimplexCategory.δ (1 : Fin 2))).op
    (X.map repeatSource.op b) = b
  erw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp,
    show twistedArrowOrdinal.map (SimplexCategory.δ (1 : Fin 2)) ≫ repeatSource =
      𝟙 ⦋1⦌ by decide, op_id,X.map_id]
  rfl

theorem toward_end :
    stdSimplex.δ (0 : Fin 2) ≫ toward b =
      SSet.const (Y := twistedArrow X)
        (SSet.Edge.id ((twistedArrowSource X).app (op ⦋0⦌) b)).edge := by
  apply SSet.yonedaEquiv.injective
  rw [CosimplicialObject.δ, ← SSet.yonedaEquiv_naturality,toward,
      Equiv.apply_symm_apply,SSet.yonedaEquiv_const]
  change X.map (twistedArrowOrdinal.map (SimplexCategory.δ (0 : Fin 2))).op
    (X.map repeatSource.op b) = _
  erw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp,
    show twistedArrowOrdinal.map (SimplexCategory.δ (0 : Fin 2)) ≫ repeatSource =
      SimplexCategory.σ 0 ≫ inl' ⦋0⦌ ⦋0⦌ by decide, op_comp, X.map_comp,
      ConcreteCategory.comp_apply]
  rfl

theorem toward_source : toward b ≫ twistedArrowSource X =
    SSet.const ((twistedArrowSource X).app (op ⦋0⦌) b) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp,toward,Equiv.apply_symm_apply,twistedArrowSource_app]
  erw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp,
    show inl' ⦋1⦌ ⦋1⦌ ≫ repeatSource =
      SimplexCategory.σ 0 ≫ inl' ⦋0⦌ ⦋0⦌ by decide, op_comp, X.map_comp,
      ConcreteCategory.comp_apply]
  have h : ∀ x : X _⦋0⦌, (SSet.const x : Δ[1] ⟶ _) =
      stdSimplex.σ (0 : Fin 1) ≫ (SSet.const x : Δ[0] ⟶ _) := fun _ => by
    rw [SSet.comp_const]
  rw [h,CosimplicialObject.σ, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_const]
  rfl

end

variable {A} (x : A _⦋0⦌)

abbrev start : (Δ[0] : SSet.{u+1}) ⟶ (T A).left := test A x ≫ (universal (J A)).left

theorem start_arrow : start x ≫ forget (J A) =
    SSet.const (Y := twistedArrow (P A)) (SSet.Edge.id (fixed x)).edge := by
  rw [start,Category.assoc,universal_fst,Corepresentation.fixed,← printedYonedaPresheaf_asVertex]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp,test,SSet.yonedaEquiv_const,SSet.yonedaEquiv_const]
  let e := SSet.Edge.id (diagramVertex (J A))
  have h := originalEndSection_diagramEdge_app e (op ⦋0⦌)
    (ULift.up (SSet.Edge.id x).edge)
  refine h.trans ?_
  have h' : (SSet.const (Y := twistedArrow (((ihom (small A)).obj (P A)))) e.edge :
      twistedArrow (small A) ⟶ _).app (op ⦋0⦌) (ULift.up (SSet.Edge.id x).edge) =
      e.edge := by
    rw [SSet.const_app]
    erw [show (unop (op ⦋0⦌)).const ⦋0⦌ 0 = 𝟙 _ by decide,op_id,CategoryTheory.Functor.map_id]
    rfl
  rw [h']
  have z := uncurry_functionSpaceDiagramPoint (J A) (small A)
  simp only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const,uncurry_eq] at z
  let v := (SSet.Edge.id (X := small A) (ULift.up x)).edge
  have w := congrArg (fun f : small A ⊗ small A ⟶ P A => f.app (op ⦋1⦌) (v,v)) z
  have idv : (J A).app (op ⦋1⦌) v = (SSet.Edge.id (printedYonedaVertex x)).edge := by
    exact NatTrans.naturality_apply (J A) (SimplexCategory.σ (0 : Fin 1)).op _
  refine Eq.trans ?_ (w.trans idv)
  have he : (SSet.const (diagramVertex (J A)) : small A ⟶ _).app (op ⦋1⦌) v = e.edge := by
    rw [SSet.const_app,show (unop (op ⦋1⦌)).const ⦋0⦌ 0 = SimplexCategory.σ 0 by decide]
    rfl
  change _ = ((ihom.ev (small A)).app (P A)).app (op ⦋1⦌)
    (v,(SSet.const (diagramVertex (J A)) : small A ⟶ _).app (op ⦋1⦌) v)
  rw [he]
  rfl

abbrev pointBase := prod.lift (SSet.const (Y := small A) (ULift.up x)) (𝟙 (P A).op)

theorem point_reach {z : (Δ[0] : SSet.{u+1}) ⟶ (T A).left}
    (hz : z ≫ (T A).hom = test A x ≫ pointMap (J A)) :
    ∃ H : (Δ[1] : SSet.{u+1}) ⟶ (T A).left,
      stdSimplex.δ (1 : Fin 2) ≫ H = z ∧ stdSimplex.δ (0 : Fin 2) ≫ H = start x ∧
      H ≫ (T A).hom ≫ prod.fst = SSet.const (ULift.up x) := by
  let b := SSet.yonedaEquiv (z ≫ forget (J A))
  have hb : (twistedArrowSource (P A)).app (op ⦋0⦌) b = fixed x := by
    have p : z ≫ forget (J A) ≫ twistedArrowSource (P A) = SSet.const (fixed x) := by
      rw [← twistedArrowProjection_fst,← Category.assoc (forget _),forget,
        pullback.condition, Category.assoc, ← Category.assoc z]
      erw [hz, index,pair,prod.lift_fst,prod.lift_fst_assoc,SSet.const_comp]
      rw [Corepresentation.fixed,← printedYonedaPresheaf_asVertex]
    rw [← Category.assoc] at p
    unfold b
    rw [← SSet.yonedaEquiv_comp,p,SSet.yonedaEquiv_const]
  let g := prod.lift (SSet.const (Y := small A) (ULift.up x)) (toward b ≫ twistedArrowTarget (P A))
  have p : toward b ≫ twistedArrowProjection (P A) = g ≫ pair (J A) := by
    apply prod.hom_ext
    · unfold g
      rw [Category.assoc,twistedArrowProjection_fst,toward_source,hb,Category.assoc,pair,
        prod.lift_fst,prod.lift_fst_assoc,SSet.const_comp,Corepresentation.fixed,← printedYonedaPresheaf_asVertex]
    · unfold g
      rw [Category.assoc,twistedArrowProjection_snd,Category.assoc,pair,prod.lift_snd,prod.lift_snd]
  let H := pullback.lift _ _ p
  have h₁ : H ≫ forget (J A) = toward b := pullback.lift_fst _ _ _
  have h₂ : H ≫ (T A).hom ≫ prod.fst = SSet.const (ULift.up x) := by
    rw [← Category.assoc, show H ≫ (T A).hom = g from pullback.lift_snd _ _ _]
    exact prod.lift_fst _ _
  have ext {a c : (Δ[0] : SSet.{u+1}) ⟶ (T A).left}
      (hf : a ≫ forget (J A) = c ≫ forget (J A))
      (hs : a ≫ (T A).hom ≫ prod.fst = c ≫ (T A).hom ≫ prod.fst) : a = c := by
    refine pullback.hom_ext hf ?_
    apply prod.hom_ext
    · exact (Category.assoc _ _ _).trans (hs.trans (Category.assoc _ _ _).symm)
    · have k : (T A).hom ≫ prod.snd = forget (J A) ≫ twistedArrowTarget (P A) := by
        have b' : forget (J A) ≫ twistedArrowProjection (P A) = (T A).hom ≫ pair (J A) :=
          pullback.condition
        rw [← twistedArrowProjection_snd, ← Category.assoc (forget _), b',Category.assoc,
          show pair (J A) ≫ prod.snd = prod.snd by unfold pair; rw [prod.lift_snd]]
      erw [Category.assoc,k,← Category.assoc,hf,Category.assoc,← k,Category.assoc]
      rfl
  refine ⟨H,ext ?_ ?_,ext ?_ ?_,h₂⟩
  · rw [Category.assoc,h₁,toward_start]
    exact (SSet.yonedaEquiv_symm_zero b).symm.trans (SSet.yonedaEquiv.symm_apply_apply _)
  · rw [Category.assoc,h₂,SSet.comp_const,← Category.assoc z,hz,index,prod.lift_fst]
  · rw [Category.assoc,h₁,toward_end,hb,start_arrow]
  · rw [Category.assoc,h₂,SSet.comp_const,start,Category.assoc,
      ← Category.assoc (universal _).left,(universal _).w]
    change _ = test A x ≫ pointMap (J A) ≫ _
    rw [← Category.assoc _,index,prod.lift_fst]

end
end RSTT.NormalizedYoneda
