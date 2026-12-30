import NormalizedYoneda.Hit

/-! An equivalence at every test object, for a *specified* comparison.

A choice of a weak equivalence between the two families is used only to
detect one additional point in the row. Transport from that point and
from the identity gives the two composites needed for two-out-of-six.
-/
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

open SSet

section
variable {X Y Z T : SSet.{u}}
private theorem middle (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ T)
    (e : simplicialGeometricWeakEquivalences (a ≫ b))
    (f : simplicialGeometricWeakEquivalences (b ≫ c)) :
    simplicialGeometricWeakEquivalences b := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at *
  rw [CategoryTheory.Functor.map_comp] at e f
  let i := inv (toKanHomotopyCategory.map a ≫ toKanHomotopyCategory.map b) ≫
    toKanHomotopyCategory.map a
  let j := toKanHomotopyCategory.map c ≫ inv (toKanHomotopyCategory.map b ≫
    toKanHomotopyCategory.map c)
  have hi : i ≫ toKanHomotopyCategory.map b = 𝟙 _ := by
    unfold i
    rw [Category.assoc, IsIso.inv_hom_id]
  have hj : toKanHomotopyCategory.map b ≫ j = 𝟙 _ := by
    unfold j
    rw [← Category.assoc,IsIso.hom_inv_id]
  have h : i = j := by rw [← Category.id_comp j,← hi,Category.assoc,hj,Category.comp_id]
  exact ⟨i,h.symm ▸ hj,hi⟩

private theorem vertical_weak {B : SSet.{u}} {P Q : Over B} {f : P ⟶ Q}
    (h : HasSimplicialHomotopyInverseOver f) : SpaceBridge.Universal f := by
  obtain ⟨g,h₁,h₂⟩ := h
  intro S t
  have u := h₁.baseChange t
  have v := h₂.baseChange t
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] at u v
  obtain ⟨u,_⟩ := u
  obtain ⟨v,_⟩ := v
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  exact ⟨((Over.pullback t).map g).left,⟨u⟩,⟨v⟩⟩

private theorem verticalOver {B : SSet.{u}} {P Q : Over B} {f g : P ⟶ Q}
    (h : Vertical f g) : SimplicialHomotopicOver f g := by
  obtain ⟨u,t,h₀,h₁⟩ := h
  refine ⟨{h := u,h₀ := h₀,h₁ := h₁,rel := ?_},t⟩
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨x,_⟩
  exact x.property.elim

private theorem overInverse {B : SSet.{u}} {P Q : Over B} {f : P ⟶ Q}
    (hp : rightFibrations P.hom) (hq : rightFibrations Q.hom)
    (h : HasSimplicialHomotopyInverseOver f) :
    HasSimplicialHomotopyInverseOver ((overOpFunctor B).map f) := by
  obtain ⟨g,h₁,h₂⟩ := h
  refine ⟨(overOpFunctor B).map g, ?_,?_⟩
  · have t := oppositeVertical ((Vertical.ofOver h₁).symm hp)
    rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_comp] at t
    exact verticalOver t
  · have t := oppositeVertical ((Vertical.ofOver h₂).symm hq)
    rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_comp] at t
    exact verticalOver t
end

section Rows

variable {A : SSet.{u}} (x : A _⦋0⦌)
abbrev Z := (Over.pullback (row A x)).obj ((overOpFunctor (W A)).obj (D A))
private theorem displayRow :
    IsPullback (pullback.fst (opFunctor.map (D A).hom) (row A x) ≫ readD A)
      (Z x).hom pointedSpacesProjection (evaluation x) := by
  have h := (IsPullback.of_hasPullback (opFunctor.map (D A).hom) (row A x)).paste_horiz (display A)
  rw [row_value] at h
  exact h

def rowIso : Z x ≅ Y x :=
  Over.isoMk (displayRow x).isoPullback (displayRow x).isoPullback_hom_snd

theorem value_via (m : T A ⟶ D A) :
    value x m = (Over.pullback (row A x)).map ((overOpFunctor (W A)).map m) ≫ (rowIso x).hom := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have h : (rowIso x).hom.left ≫ down x =
        pullback.fst (opFunctor.map (D A).hom) (row A x) ≫ readD A :=
      (displayRow x).isoPullback_hom_fst
    have w : ((Over.pullback (row A x)).map ((overOpFunctor (W A)).map m)).left ≫
        pullback.fst (opFunctor.map (D A).hom) (row A x) =
        pullback.fst (left A).hom (row A x) ≫ opFunctor.map m.left := pullback.lift_fst _ _ _
    change _ ≫ down x = _ ≫ down x
    rw [value_read,Over.comp_left,Category.assoc,h,reassoc_of% w]
  · exact (Over.w _).trans (Over.w _).symm

theorem universal_value [A.Quasicategory] (m : T A ⟶ D A)
    (hm : HasSimplicialHomotopyInverseOver m) : SpaceBridge.Universal (value x m) := by
  let : (NaturalYoneda.P A).Quasicategory := functorSimplicialSet_quasicategory _ _
  intro S v
  have h := vertical_weak (overInverse (family_right (J A)) (D_right A) hm) (v ≫ row A x)
  rw [value_via,CategoryTheory.Functor.map_comp,Over.comp_left]
  unfold SpaceBridge.W
  apply simplicialGeometricWeakEquivalences.comp_mem
  · let e := Over.pullbackComp v (row A x)
    have k := congrArg Over.Hom.left (e.hom.naturality ((overOpFunctor (W A)).map m))
    simp only [Over.comp_left,CategoryTheory.Functor.comp_map] at k
    erw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso
        (e.hom.app (left A)).left,← k,simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
    exact h
  · exact simplicialGeometricWeakEquivalences.of_isIso
      ((Over.pullback v ⋙ Over.forget _).map (rowIso x).hom)

theorem detected [A.Quasicategory] (f : F x ⟶ Y x)
    {z : (Δ[0] : SSet.{u+1}) ⟶ simplicialUndercategory onePointSpaceVertex.{u}}
    (hz : Normalized x z)
    (h : Motion pointedSpacesProjection (path (fixed x) ≫ evaluation x)
      (startAt z) (f.left ≫ down x))
    (G : (NaturalYoneda.small A).op ⟶ spaces.{u}) :
    simplicialGeometricWeakEquivalences
      ((Over.pullback (SSet.const (X := Δ[0]) (SSet.functionSpaceVertexEquiv _ _ G))).map f).left := by
  let : (NaturalYoneda.P A).Quasicategory := functorSimplicialSet_quasicategory _ _
  have v := TwistedTransfer.Laws.change
    (SSet.stdSimplex.isTerminalObj₀.from (fixedSourceArrows (fixed x))) hz
  simp only [whiskerRight_fst_assoc,Category.assoc] at v
  let M : Match pointedSpacesProjection (evaluation x) (fixed x) (unitPoint x) :=
    ⟨f,prepend leftFibrations_pointedSpacesProjection v h⟩
  exact M.weak _ (at_index G (printedYonedaEvaluationVertex x))
    leftFibrations_pointedSpacesProjection
    (point_motion _ _ _ _ (GrothPoint.identityPoint_over x)) (BiEvaluation.point_weak x G)

theorem canonical [A.Quasicategory] (M : Comparison A) (B : Row x)
    (G : (NaturalYoneda.small A).op ⟶ spaces.{u}) :
    simplicialGeometricWeakEquivalences
      ((Over.pullback (SSet.const (X := Δ[0]) (SSet.functionSpaceVertexEquiv _ _ G))).map
        (B.map ≫ value x M.map)).left := by
  refine detected x _ (M.atUnit x) ?_ G
  exact pushTransport M x B

private theorem shift [A.Quasicategory] (k : (Δ[0] : SSet.{u+1}) ⟶ fixedSourceArrows (fixed x))
    (h : k ≫ fixedSourceArrowsTarget (fixed x) = SSet.const (fixed x)) :
    ∃ w : F x ⟶ F x, Motion (fixedSourceArrowsTarget (fixed x)) (path (fixed x))
      (startAt k) w.left := by
  let : (NaturalYoneda.P A).Quasicategory := functorSimplicialSet_quasicategory _ _
  have sq : CommSq (startAt k) SSet.ι₀ (fixedSourceArrowsTarget (fixed x)) (path (fixed x)) :=
    ⟨by rw [startAt, Category.assoc, h,SSet.comp_const,path_zero]⟩
  obtain ⟨l⟩ := ((leftAnodyneExtensions_initialCylinderEndpoint _ _
    (leftFibrations_fixedSourceArrowsTarget (fixed x))).sq_hasLift sq).exists_lift
  have w : (SSet.ι₁ ≫ l.l) ≫ fixedSourceArrowsTarget (fixed x) =
      fixedSourceArrowsTarget (fixed x) := by
    rw [Category.assoc,l.fac_right,path_one]
  exact ⟨Over.homMk _ w,l.l,l.fac_right,l.fac_left,rfl⟩

theorem second_point [A.Quasicategory] (B : Row x) (m : T A ⟶ D A)
    (hm : HasSimplicialHomotopyInverseOver m) :
    ∃ k : (Δ[0] : SSet.{u+1}) ⟶ fixedSourceArrows (fixed x),
      k ≫ fixedSourceArrowsTarget (fixed x) = SSet.const (fixed x) ∧
      Normalized x (k ≫ (B.map ≫ value x m).left ≫ down x) := by
  obtain ⟨_,d,_,hu⟩ := chosen A
  obtain ⟨n,_,hn⟩ := hm
  have v : Vertical ((d ≫ n) ≫ m) d := by
    simpa only [Category.assoc,Category.comp_id] using (Vertical.ofOver hn).pre d
  have hz := normalizedWith x (d ≫ n) v (hu x)
  obtain ⟨k,hk,t⟩ := reached x (z:=test A x ≫ (d ≫ n).left)
    (by rw [Category.assoc,Over.w]; rfl)
  have l := TwistedTransfer.Laws.change k B.transport
  rw [startAt,← Category.assoc k,show k ≫ SSet.stdSimplex.isTerminalObj₀.from _ = 𝟙 _
    from SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,Category.id_comp] at l
  have r := push (readT_over A m) (constant_motion (left_fibration A) t l)
  refine ⟨k,hk,?_⟩
  rw [Over.comp_left,Category.assoc B.map.left,value_read]
  apply prepend leftFibrations_pointedSpacesProjection hz
  have w := (motion_endpoints hz).2
  erw [ι₁_fst_assoc] at w
  simp only [base,Category.assoc] at r
  rw [w,Category.assoc _ (readT A m),readT_over]
  simpa only [Category.assoc] using r

private theorem two_tests [A.Quasicategory] (B : Row x)
    (G : (NaturalYoneda.small A).op ⟶ spaces.{u}) :
    ∃ w : F x ⟶ F x, simplicialGeometricWeakEquivalences
      ((Over.pullback (SSet.const (X := Δ[0]) (SSet.functionSpaceVertexEquiv _ _ G))).map
        (w ≫ B.map)).left := by
  obtain ⟨m,hm⟩ := uncorrected A
  obtain ⟨k,hk,h⟩ := second_point x B m hm
  obtain ⟨w,hw⟩ := shift x k hk
  let j := B.map ≫ value x m
  have sq : (j.left ≫ down x) ≫ pointedSpacesProjection =
      fixedSourceArrowsTarget (fixed x) ≫ evaluation x := by
    rw [Category.assoc,down,pullback.condition,← Category.assoc]
    exact congrArg (· ≫ evaluation x) j.w
  have u := push sq hw
  rw [startAt,Category.assoc,← startAt,← Category.assoc w.left] at u
  have b := detected x (w ≫ j) h u G
  unfold j at b
  let v := SSet.const (X := Δ[0]) (SSet.functionSpaceVertexEquiv _ _ G)
  rw [← Category.assoc,CategoryTheory.Functor.map_comp,Over.comp_left] at b
  exact ⟨w,simplicialGeometricWeakEquivalences.of_postcomp _ _ (universal_value x m hm v) b⟩

theorem row_weak [A.Quasicategory] (M : Comparison A)
    (G : (NaturalYoneda.small A).op ⟶ spaces.{u}) :
    simplicialGeometricWeakEquivalences
      ((Over.pullback (SSet.const (X := Δ[0]) (SSet.functionSpaceVertexEquiv _ _ G))).map
        (value x M.map)).left := by
  obtain ⟨B⟩ := row_exists x
  have r := canonical x M B G
  obtain ⟨w,l⟩ := two_tests x B G
  rw [CategoryTheory.Functor.map_comp,Over.comp_left] at l r
  exact simplicialGeometricWeakEquivalences.of_precomp _ _ (middle _ _ _ l r) r

theorem row_fibre [A.Quasicategory] (M : Comparison A)
    (v : (Δ[0] : SSet.{u+1}) ⟶ NaturalYoneda.P A) :
    simplicialGeometricWeakEquivalences ((Over.pullback (v ≫ row A x)).map
      ((overOpFunctor (W A)).map M.map)).left := by
  have h : simplicialGeometricWeakEquivalences ((Over.pullback v).map (value x M.map)).left := by
    obtain ⟨y,rfl⟩ := SSet.yonedaEquiv.symm.surjective v
    obtain ⟨G,rfl⟩ := (SSet.functionSpaceVertexEquiv (NaturalYoneda.small A).op spaces.{u}).surjective y
    rw [SSet.yonedaEquiv_symm_zero]
    exact row_weak x M G
  rw [value_via, CategoryTheory.Functor.map_comp, Over.comp_left] at h
  erw [simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso] at h
  let e := Over.pullbackComp v (row A x)
  have k := congrArg Over.Hom.left (e.hom.naturality ((overOpFunctor (W A)).map M.map))
  simp only [Over.comp_left,CategoryTheory.Functor.comp_map] at k
  erw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
      (e.hom.app ((overOpFunctor (W A)).obj (D A))).left,k,
      simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact h

theorem Comparison.equivalence [A.Quasicategory] (M : Comparison A) :
    HasSimplicialHomotopyInverseOver M.map := by
  let : (NaturalYoneda.P A).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hF := family_right (J A)
  have hG := D_right A
  refine ((rightFibrationPointwiseEquivalence_tfae M.map hF hG).out 1 2).mp
    (rightFibrationPointwiseEquivalence_of_contravariantHEquivalences M.map hF hG
      ((contravariantHEquivalences_iff M.map).2 ?_))
  apply (covariantHEquivalences_iff_geometric_vertexFibres _
    (left_fibration A) ((rightFibrations_iff_op_leftFibrations _).1 hG)).2
  intro v
  let x : A _⦋0⦌ := (SSet.opObjEquiv (SSet.yonedaEquiv (v ≫ first))).down
  have hv : v ≫ first = SSet.const (printedYonedaEvaluationVertex x) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  have h := row_fibre x M (v ≫ second)
  rw [← factor x hv,← Category.assoc]
  exact h

theorem Comparison.universal [A.Quasicategory] (M : Comparison A) :
    SpaceBridge.Universal ((overOpFunctor (W A)).map M.map) := by
  let : (NaturalYoneda.P A).Quasicategory := functorSimplicialSet_quasicategory _ _
  intro S v
  exact vertical_weak (overInverse (family_right (J A)) (D_right A) M.equivalence) v

end Rows

end
end RSTT.NormalizedYoneda
