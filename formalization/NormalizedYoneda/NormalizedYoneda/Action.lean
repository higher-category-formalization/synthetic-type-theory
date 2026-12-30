import NormalizedYoneda.Edge

/-! Source transport for a natural endomorphism. -/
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

open SSet HigherToposTheory.WeakExponentialLimit
variable {K C : SSet.{u}} (J : K ⟶ C)

def applyTwisted : twistedArrow K ⊗ twistedArrow ((ihom K).obj C) ⟶ twistedArrow C where
  app d := ↾fun z => ((ihom.ev K).app C).app (twistedArrowOrdinal.op.obj d) (z.1, z.2)
  naturality {_ _} f := ((ihom.ev K).app C).naturality (twistedArrowOrdinal.op.map f)

theorem apply_source :
    applyTwisted (K := K) (C := C) ≫ twistedArrowSource C =
      (twistedArrowSource K ⊗ₘ twistedArrowSource ((ihom K).obj C)) ≫ (ihom.ev K).app C := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro z
  exact (((ihom.ev K).app C).naturality_apply (AugmentedSimplexCategory.inl' d d).op _).symm

theorem apply_target :
    applyTwisted (K := K) (C := C) ≫ twistedArrowTarget C =
      (twistedArrowTarget K ⊗ₘ twistedArrowTarget ((ihom K).obj C)) ≫ opFunctor.map ((ihom.ev K).app C) := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro z
  exact (((ihom.ev K).app C).naturality_apply (AugmentedSimplexCategory.inr' d d).op _).symm

abbrev idSection := along J (SSet.Edge.id (diagramVertex J))

def action (e : group J) :=
  twistedArrow K ◁ toIdentity e ≫ applyTwisted

private abbrev tip (T : SSet.{u}) :=
  CartesianMonoidalCategory.lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T)

theorem action_start (e : group J) : ι₀ ≫ action J e = along J e := by
  have q : tip (twistedArrow K) ≫ twistedArrow K ◁ stdSimplex.δ (1 : Fin 2) = ι₀ := rfl
  rw [action, ← q, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, toIdentity_start]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact (originalEndSection_diagramEdge_app e d x).symm

theorem action_end (e : group J) : ι₁ ≫ action J e = idSection J := by
  have q : tip (twistedArrow K) ≫ twistedArrow K ◁ stdSimplex.δ (0 : Fin 2) = ι₁ := rfl
  rw [action, ← q, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, toIdentity_end]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact (originalEndSection_diagramEdge_app (SSet.Edge.id (diagramVertex J)) d x).symm

def line (e : group J) : (K ⨯ C.op) ⊗ Δ[1] ⟶ C ⨯ C.op :=
  prod.lift (prod.fst ▷ Δ[1] ≫ uncurry (SSet.yonedaEquiv.symm e.edge)) (fst _ _ ≫ prod.snd)

theorem action_over (e : group J) : action J e ≫ twistedArrowProjection C =
    pointMap J ▷ Δ[1] ≫ line J e := by
  apply prod.hom_ext
  · rw [Category.assoc,twistedArrowProjection_fst,action,Category.assoc,apply_source,
      line,Category.assoc,prod.lift_fst,← MonoidalCategory.comp_whiskerRight_assoc,
      pointMap,prod.lift_fst,uncurry_eq]
    rw [← Category.assoc,← Category.assoc, ← MonoidalCategory.id_tensorHom,
      ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom,toIdentity_source,Category.id_comp, Category.id_comp,Category.comp_id]
  · rw [Category.assoc,twistedArrowProjection_snd,action,Category.assoc,apply_target,
      line,Category.assoc,prod.lift_snd,whiskerRight_fst_assoc,pointMap,prod.lift_snd]
    rw [← Category.assoc, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom,toIdentity_target,Category.id_comp]
    apply SSet.hom_ext
    rintro ⟨d⟩
    apply ConcreteCategory.hom_ext
    intro z
    apply opObjEquiv.injective
    let X := (ihom K).obj C
    have h : CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (diagramVertex J)) ≫
        (ihom.ev K).app C = J := by
      have h := uncurry_functionSpaceDiagramPoint J K
      simp only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const,
        uncurry_eq] at h
      have hh := congrArg (CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K) ≫ ·) h
      simpa using hh
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op d))
      (opObjEquiv ((twistedArrowTarget K).app (op d) z.1))


private theorem evaluateJ {T : SSet.{u}} (z : T ⟶ K) :
    CartesianMonoidalCategory.lift z (SSet.const (diagramVertex J)) ≫
        (ihom.ev K).app C = z ≫ J := by
  have h := uncurry_functionSpaceDiagramPoint J T
  simp only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const,
    uncurry_eq] at h
  have hh := congrArg (CartesianMonoidalCategory.lift z (𝟙 T) ≫ ·) h
  simpa using hh

theorem line_boundary (e : group J) {t : Fin 2} (τ : (K ⨯ C.op) ⟶ (K ⨯ C.op) ⊗ Δ[1])
    (τ₁ : τ ≫ fst _ _ = 𝟙 _) (τ₂ : τ ≫ snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm t))
    (h : ((ihom K).obj C).map (SimplexCategory.δ t.rev).op e.edge = diagramVertex J) :
    τ ≫ line J e = pair J := by
  let g := (SSet.yonedaEquiv (X := (ihom K).obj C) (n := ⦋1⦌)).symm e.edge
  have hg : (SSet.const (stdSimplex.obj₀Equiv.symm t) : K ⨯ C.op ⟶ _) ≫ g =
      SSet.const (diagramVertex J) := by
    have k : (stdSimplex.δ t.rev) ≫ g = SSet.const (diagramVertex J) := by
      apply SSet.yonedaEquiv.injective
      rw [CosimplicialObject.δ, ← SSet.yonedaEquiv_naturality,SSet.yonedaEquiv_const]
      unfold g
      rw [Equiv.apply_symm_apply]
      exact h
    have q : (stdSimplex.δ t.rev : (Δ[0] : SSet.{u}) ⟶ _) =
        SSet.const (stdSimplex.obj₀Equiv.symm t) := by
      fin_cases t
      · exact stdSimplex.δ_one_eq_const
      · exact stdSimplex.δ_zero_eq_const
    rw [q] at k
    simpa using congrArg (stdSimplex.isTerminalObj₀.from (K ⨯ C.op) ≫ ·) k
  apply prod.hom_ext
  · rw [Category.assoc,line,prod.lift_fst,pair,prod.lift_fst,uncurry_eq,← Category.assoc,
        ← Category.assoc, ← evaluateJ J]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [reassoc_of% τ₁]
    · simp only [Category.assoc,whiskerLeft_snd,whiskerRight_snd_assoc,reassoc_of% τ₂,lift_snd]
      exact hg
  · simp [line,pair,← Category.assoc, τ₁]

theorem line_start (e : group J) : ι₀ ≫ line J e = pair J :=
  line_boundary J e (t:=0) _ (ι₀_fst _) (ι₀_snd _) e.src_eq

theorem line_end (e : group J) : ι₁ ≫ line J e = pair J :=
  line_boundary J e (t:=1) _ (ι₁_fst _) (ι₁_snd _) e.tgt_eq

def universal : Test J ⟶ Family J :=
  let ei := SSet.Edge.id (diagramVertex J)
  have h : idSection J ≫ twistedArrowProjection C = pointMap J ≫ pair J := by
    rw [← action_end J ei, Category.assoc, action_over, ι₁_comp_assoc, line_end]
  Over.homMk (pullback.lift _ _ h) (pullback.lift_snd _ _ _)

theorem universal_fst : (universal J).left ≫ forget J = idSection J :=
  pullback.lift_fst _ _ _


end
end RSTT.NormalizedYoneda
