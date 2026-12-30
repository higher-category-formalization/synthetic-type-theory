import SpaceBridge.Fibers
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence

/-! Compress a zigzag of left fibrations to a single map, with all base changes. -/
open CategoryTheory Limits Opposite SSet MorphismProperty
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
open HigherToposTheory

namespace RSTT.Simplicial.SpaceBridge
open Transfer Transfer.Reedy DirectedUniverse
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

variable {B : SSet.{u}} {P Q R : Over B}

/-- A single comparison over the given base, stable under every change of base. -/
def Universal (f : P ⟶ Q) :=
  ∀ {T : SSet.{u}} (t : T ⟶ B), W ((Over.pullback t).map f).left

def Rel (P Q : Over B) : Prop := ∃ f : P ⟶ Q, Universal f

theorem Rel.iso (e : P ≅ Q) : Rel P Q := by
  refine ⟨e.hom,fun t => ?_⟩
  exact simplicialGeometricWeakEquivalences.of_isIso
    ((Over.pullback t ⋙ Over.forget _).map e.hom)

theorem Rel.trans (a : Rel P Q) (b : Rel Q R) : Rel P R := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  refine ⟨f ≫ g, fun t => ?_⟩
  rw [Functor.map_comp, Over.comp_left]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (hf _) (hg _)

theorem Rel.change (a : Rel P Q) {T : SSet.{u}} (t : T ⟶ B) :
    Rel ((Over.pullback t).obj P) ((Over.pullback t).obj Q) := by
  obtain ⟨f,hf⟩ := a
  refine ⟨(Over.pullback t).map f, fun v => ?_⟩
  let e := Over.pullbackComp v t
  have h := congrArg Over.Hom.left (e.hom.naturality f)
  simp only [Over.comp_left,Functor.comp_map] at h
  unfold W
  erw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso (e.hom.app P).left,← h,
      simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact hf _

theorem reflectSquare (O : SSet.{u} ⥤ SSet.{v}) [PreservesFiniteLimits O]
    (k : P ⟶ Q) (g : (Over.post O).obj P ⟶ (Over.post O).obj Q)
    (e : O.map k.left = g.left) {T : SSet.{u}} (t : T ⟶ B)
    (h : W ((Over.pullback (O.map t)).map g).left) :
    W (O.map ((Over.pullback t).map k).left) := by
  let b := k.left
  let a := PreservesPullback.iso O P.hom t
  let c := PreservesPullback.iso O Q.hom t
  have eq : O.map ((Over.pullback t).map k).left ≫ c.hom =
      a.hom ≫ ((Over.pullback (O.map t)).map g).left := by
    apply pullback.hom_ext
    · have h₁ : ((Over.pullback t).map k).left ≫ pullback.fst Q.hom t =
          pullback.fst P.hom t ≫ b := pullback.lift_fst _ _ _
      have h₂ : ((Over.pullback (O.map t)).map g).left ≫ pullback.fst (O.map Q.hom) (O.map t) =
          pullback.fst (O.map P.hom) (O.map t) ≫ g.left := pullback.lift_fst _ _ _
      rw [Category.assoc,Category.assoc,h₂,PreservesPullback.iso_hom_fst,← Functor.map_comp,
        h₁,Functor.map_comp,e,PreservesPullback.iso_hom_fst_assoc]
    · have h₁ : ((Over.pullback t).map k).left ≫ pullback.snd Q.hom t =
          pullback.snd P.hom t := pullback.lift_snd _ _ _
      have h₂ : ((Over.pullback (O.map t)).map g).left ≫ pullback.snd (O.map Q.hom) (O.map t) =
          pullback.snd (O.map P.hom) (O.map t) := pullback.lift_snd _ _ _
      rw [Category.assoc,Category.assoc,h₂,PreservesPullback.iso_hom_snd,← Functor.map_comp,
        h₁,PreservesPullback.iso_hom_snd]
  unfold W
  erw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ c.hom,eq,
    simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact h

theorem Rel.reverse (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (f : P ⟶ Q) (hf : covariantHEquivalences B f) : Rel Q P := by
  let O := SSet.opFunctor.{u}
  let : O.IsEquivalence := opEquivalence.isEquivalence_functor
  let F := overOpFunctor B
  have p : rightFibrations (F.obj P).hom := (leftFibrations_iff_op_rightFibrations _).mp hp
  have q : rightFibrations (F.obj Q).hom := (leftFibrations_iff_op_rightFibrations _).mp hq
  have h := rightFibrationPointwiseEquivalence_of_contravariantHEquivalences
    (F.map f) p q (contravariantHEquivalences_op_of_covariantHEquivalences f hf)
  obtain ⟨g,l,r⟩ := ((rightFibrationPointwiseEquivalence_tfae (F.map f) p q).out 1 2).mp h
  have inv : HasSimplicialHomotopyInverseOver g := ⟨F.map f,r,l⟩
  have u : RightFibrationPointwiseEquivalence g := ((rightFibrationPointwiseEquivalence_tfae g q p).out 1 2).mpr inv
  let b := O.preimage g.left
  have e : O.map b = g.left := O.map_preimage _
  have w : b ≫ P.hom = Q.hom := by
    apply O.map_injective
    rw [Functor.map_comp,e]
    exact g.w
  let k : Q ⟶ P := Over.homMk b w
  refine ⟨k,fun t => ?_⟩
  have wh := kanIso_pullback_of_rightFibrations_of_vertexFibers g q p (fun v =>
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse (u v))) (O.map t)
  apply (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).mp
  exact reflectSquare O k g e t ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mpr wh)

theorem Rel.of_zigzag (h : LeftFibrationCovariantZigzag P Q) : Rel P Q := by
  suffices Rel P Q ∧ Rel Q P from this.1
  induction h with
  | refl => exact ⟨.iso (.refl _),.iso (.refl _)⟩
  | rel _ _ h =>
    obtain ⟨hp,hq,f,hf⟩ := h
    exact ⟨⟨f,fun t => simplicialGeometricWeakEquivalences_pullback_of_covariantHEquivalences
      f hp hq hf t⟩, .reverse hp hq f hf⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact ⟨i.1.trans j.1,j.2.trans i.2⟩

theorem Rel.down (a : Rel ((Over.post L).obj P) ((Over.post L).obj Q)) :
    Rel P Q := by
  let : PreservesFiniteLimits L.{u} := liftLimits
  obtain ⟨g,hg⟩ := a
  let F := fullyFaithfulSSetULift.{u,u+1}
  let k := F.preimage (show L.obj P.left ⟶ L.obj Q.left from g.left)
  have h : L.map k = g.left := F.map_preimage _
  have w : k ≫ Q.hom = P.hom := by
    apply F.map_injective
    rw [Functor.map_comp,h]
    exact g.w
  refine ⟨Over.homMk k w, fun t =>
    (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u,u+1} _).mp ?_⟩
  exact reflectSquare L (Over.homMk k w) g h t (hg _)

theorem Rel.up (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom) (a : Rel P Q) :
    Rel ((Over.post L).obj P) ((Over.post L).obj Q) := by
  obtain ⟨f,hf⟩ := a
  let U := (Over.post (X := B) L)
  refine ⟨U.map f,fun t => simplicialGeometricWeakEquivalences_pullback_of_covariantHEquivalences
    (U.map f) (liftLeft hp) (liftLeft hq) ?_ t⟩
  apply (covariantHEquivalences_iff_geometric_vertexFibres _ (liftLeft hp) (liftLeft hq)).mpr
  intro v
  obtain ⟨s,rfl⟩ : ∃ s : B _⦋0⦌, SSet.const (point s) = v :=
    ⟨(SSet.yonedaEquiv v).down, SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)⟩
  let t := (SSet.const s : Δ[0] ⟶ B)
  let t' := (SSet.const (point s) : Δ[0] ⟶ L.obj B)
  let g := ((Over.pullback t').map (U.map f)).left
  let k := ((Over.pullback t).map f).left
  have eq : (liftFiber P.hom s).hom ≫ g = L.map k ≫ (liftFiber Q.hom s).hom := by
    apply pullback.hom_ext
    · have e : g ≫ pullback.fst (L.map Q.hom) t' =
          pullback.fst (L.map P.hom) t' ≫ L.map f.left := pullback.lift_fst _ _ _
      have d : k ≫ pullback.fst Q.hom t = pullback.fst P.hom t ≫ f.left := pullback.lift_fst _ _ _
      unfold liftFiber
      dsimp only
      erw [Category.assoc,e,Category.assoc,IsPullback.isoPullback_hom_fst,
        IsPullback.isoPullback_hom_fst_assoc,← Functor.map_comp,← Functor.map_comp,d]
    · have e : g ≫ pullback.snd (L.map Q.hom) t' =
          pullback.snd (L.map P.hom) t' := pullback.lift_snd _ _ _
      have d : k ≫ pullback.snd Q.hom t = pullback.snd P.hom t := pullback.lift_snd _ _ _
      unfold liftFiber
      dsimp only
      erw [Category.assoc,e,Category.assoc,IsPullback.isoPullback_hom_snd,
        IsPullback.isoPullback_hom_snd,← Category.assoc,← Functor.map_comp,d]
  erw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso
    (liftFiber P.hom s).hom,eq,simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).mpr (hf _)

end
end RSTT.Simplicial.SpaceBridge
