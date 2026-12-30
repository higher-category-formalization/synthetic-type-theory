import DiagramTransport.Box

/-! Restriction to the zero row, relative to a simplicial parameter. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.Simplicial.DiagramTransport
open SpaceBridge Transfer Transfer.Reedy DirectedUniverse
open Transfer.Double Families Split
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
open scoped LeanFormalizations.CompleteSegalSpaces
open CartesianMonoidalCategory
variable {P E X : BisimplicialSet.{u}} {p : E ⟶ X} {K L : SSet.{u}}

private theorem face (P : BisimplicialSet.{u}) (K : SSet.{u}) :
    ε (P ⊗ discrete.obj K) = ε P ▷ discrete.obj K := by
  ext i j x; rfl

/-- The input already specified on K must be preserved strictly, including
its higher vertical simplices. -/
theorem extend {j : K ⟶ L} [Mono j] (hr : IsReedyFibrant P)
    (hp : IsReedyLeftFibration p) (hx : IsSegalSpace X)
    (a : P ⊗ discrete.obj K ⟶ E) (b : P ⊗ discrete.obj L ⟶ X)
    (f : rowZero.obj P ⊗ L ⟶ rowZero.obj E)
    (ha : a ≫ p = P ◁ discrete.map j ≫ b)
    (hf : f ≫ rowZero.map p = rowZero.map b)
    (e : rowZero.obj P ◁ j ≫ f = rowZero.map a) :
    ∃ t, t ≫ p = b ∧ P ◁ discrete.map j ≫ t = a ∧ rowZero.map t = f := by
  let s := CategoryTheory.Functor.PushoutObjObj.ofHasPushout
    (curriedTensor BisimplicialSet.{u}) (ε P) (discrete.map j)
  let A := verticallyDiscreteAdjRowZero.{u}
  let v : discrete.obj (rowZero.obj (P ⊗ discrete.obj L)) ⟶ E := (A.homEquiv _ _).symm f
  have cv : v ≫ p = (ε P ▷ discrete.obj L) ≫ b := by
    rw [← face]
    exact (A.homEquiv_naturality_right_symm f p).symm.trans
      ((congrArg (A.homEquiv _ _).symm hf).trans (A.counit_naturality b))
  have ce : ε P ▷ discrete.obj K ≫ a = discrete.obj (rowZero.obj P) ◁ discrete.map j ≫ v := by
    rw [← face]
    exact (A.counit_naturality a).symm.trans
      ((congrArg (A.homEquiv _ _).symm e.symm).trans (A.homEquiv_naturality_left_symm _ _))
  let w := s.isPushout.desc a v ce
  have h : CommSq w s.ι p b := by
    constructor
    apply s.isPushout.hom_ext
    · rw [← Category.assoc,← Category.assoc,s.inl_ι]
      exact (congrArg (· ≫ p) (s.isPushout.inl_desc _ _ _)).trans ha
    · rw [← Category.assoc,← Category.assoc,s.inr_ι]
      exact (congrArg (· ≫ p) (s.isPushout.inr_desc _ _ _)).trans cv
  have : Mono (discrete.map j) := by infer_instance
  have lift := counitBox hr hp hx s
  obtain ⟨m⟩ := (lift.sq_hasLift h).exists_lift
  refine ⟨m.l,m.fac_right,?_,?_⟩
  · exact (congrArg (· ≫ m.l) s.inl_ι.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (s.inl ≫ ·) m.fac_left).trans
        (s.isPushout.inl_desc _ _ _)))
  · apply (A.homEquiv _ _).symm.injective
    refine (A.counit_naturality m.l).trans ?_
    change ε (P ⊗ discrete.obj L) ≫ m.l = v
    rw [face]
    exact (congrArg (· ≫ m.l) s.inr_ι.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (s.inr ≫ ·) m.fac_left).trans
        (s.isPushout.inr_desc _ _ _)))

end
end RSTT.Simplicial.DiagramTransport
