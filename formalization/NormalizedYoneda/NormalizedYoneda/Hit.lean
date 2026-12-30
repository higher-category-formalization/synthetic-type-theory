import NormalizedYoneda.Reach
import NormalizedYoneda.Evaluation

/-! Testing a fixed-source comparison on a point above the representable. -/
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
variable {E B : SSet.{u}} {p : E ⟶ B}

theorem constant_motion (hp : leftFibrations p) {a b c : (Δ[0] : SSet.{u}) ⟶ E}
    {l : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ B}
    (u : Motion p l a b) (v : Motion p l a c) : Motion p (base (b ≫ p)) b c := by
  let z := SSet.yonedaEquiv (b ≫ p)
  have hb : b ≫ p = SSet.const z := by
    rw [← SSet.yonedaEquiv_symm_zero]
    exact (SSet.yonedaEquiv.symm_apply_apply _).symm
  have hc : c ≫ p = SSet.const z :=
    (motion_endpoints v).2.symm.trans ((motion_endpoints u).2.trans hb)
  let f := pullback.lift b (𝟙 Δ[0]) (hb.trans (Category.id_comp _).symm)
  let g := pullback.lift c (𝟙 Δ[0]) (hc.trans (Category.id_comp _).symm)
  have hf : f ≫ pullback.fst _ _ = b := pullback.lift_fst _ _ _
  have hg : g ≫ pullback.fst _ _ = c := pullback.lift_fst _ _ _
  obtain ⟨H⟩ := Corepresentation.unique hp (f:=f) (g:=g) (b:=l) (i:=a)
    (by rw [hf]; exact u) (by rw [hg]; exact v)
  refine ⟨H.h ≫ pullback.fst _ _,?_,?_,?_⟩
  · rw [Category.assoc,pullback.condition,base,hb,SSet.comp_const,SSet.comp_const,SSet.comp_const]
  · rw [← Category.assoc,H.h₀,hf]
  · rw [← Category.assoc,H.h₁,hg]

theorem as_arrow {X : SSet.{u}} {x : X _⦋0⦌} (l : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h : ι₀ ≫ l = SSet.const x) :
    ∃ k : (Δ[0] : SSet.{u}) ⟶ fixedSourceArrows x, k ▷ Δ[1] ≫ path x = l := by
  let j := (β_ (Δ[0] : SSet.{u}) Δ[1]).inv ≫ l
  have hj : leftCylinderEndpoint 0 _ ≫ j = SSet.const x := by
    unfold j
    rw [← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc,Iso.hom_inv_id_assoc,h]
  let k := (fixedSourceArrowsHomEquiv x).symm ⟨j,hj⟩
  refine ⟨k,?_⟩
  rw [path, ← Category.assoc,BraidedCategory.braiding_naturality_left,
    Category.assoc,← fixedSourceArrowsHomEquiv_naturality, Category.comp_id]
  unfold k
  rw [Equiv.apply_symm_apply]
  exact Iso.hom_inv_id_assoc _ _

end

variable {A : SSet.{u}} (x : A _⦋0⦌)

abbrev first := opFunctor.map (prod.fst : W A ⟶ NaturalYoneda.small A)
abbrev second := opFunctor.map (prod.snd : W A ⟶ (NaturalYoneda.P A).op) ≫
  (opFunctorCompOpFunctorIso.app (NaturalYoneda.P A)).hom

theorem row_second : row A x ≫ second (A:=A) = 𝟙 _ := by
  erw [row,second,Category.assoc,← Category.assoc (opFunctor.map _) (opFunctor.map _),← opFunctor.map_comp,
    prod.lift_snd,opFunctor.map_id,Category.id_comp,Iso.inv_hom_id]

theorem factor {X : SSet.{u+1}} {u : X ⟶ (W A).op}
    (h : u ≫ first = SSet.const (printedYonedaEvaluationVertex x)) :
    u ≫ second ≫ row A x = u := by
  apply (cancel_mono (Limits.prodComparison SSet.opFunctor (NaturalYoneda.small A)
    (NaturalYoneda.P A).op)).1
  apply prod.hom_ext
  · simp only [Category.assoc,Limits.prodComparison_fst]
    simp only [← opFunctor.map_comp,
      prod.lift_fst,SSet.comp_const,op_const]
    exact h.symm
  · simp only [row,second,Category.assoc,Iso.hom_inv_id_assoc,Limits.prodComparison_snd,
      ← opFunctor.map_comp,prod.lift_snd,Category.comp_id]

theorem opVertex (i : Fin 2) :
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : (Δ[0]:SSet.{u}) ⟶ Δ[1]) ≫
      (SSet.stdSimplex.opIso ⦋1⦌).inv =
    (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i.rev) : Δ[0] ⟶ Δ[1]) := by
  rw [op_const,SSet.comp_const]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  apply SSet.opObjEquiv.injective
  apply SSet.stdSimplex.ext
  intro j
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply,SSet.stdSimplex.opIso_inv_app_hom_apply]
  rfl

theorem reached {z : (Δ[0] : SSet.{u+1}) ⟶ (T A).left}
    (hz : z ≫ (T A).hom = test A x ≫ pointMap (J A)) :
    ∃ k : (Δ[0] : SSet.{u+1}) ⟶ fixedSourceArrows (fixed x),
      k ≫ fixedSourceArrowsTarget (fixed x) = SSet.const (fixed x) ∧
      Motion (left A).hom (k ▷ Δ[1] ≫ path (fixed x) ≫ row A x) (identity A x) (reverse z) := by
  obtain ⟨H,h₀,h₁,hs⟩ := point_reach x hz
  let v := (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map H
  let a := snd (Δ[0] : SSet.{u+1}) Δ[1] ≫ v
  have a₀ : ι₀ ≫ a = identity A x := by
    unfold a v
    rw [← Category.assoc,ι₀_snd,← Category.assoc,opVertex,Category.assoc,← opFunctor.map_comp]
    change _ ≫ opFunctor.map ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ H) = _
    rw [← SSet.stdSimplex.δ_zero_eq_const,h₁]
  have a₁ : ι₁ ≫ a = reverse z := by
    unfold a v
    rw [← Category.assoc,ι₁_snd,← Category.assoc,opVertex,Category.assoc,← opFunctor.map_comp]
    change _ ≫ opFunctor.map ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ H) = _
    rw [← SSet.stdSimplex.δ_one_eq_const,h₀]
  have hs' : a ≫ (left A).hom ≫ first = SSet.const (printedYonedaEvaluationVertex x) := by
    change a ≫ opFunctor.map (T A).hom ≫ opFunctor.map _ = _
    unfold a v
    rw [Category.assoc,Category.assoc,← opFunctor.map_comp,← opFunctor.map_comp,
      hs,op_const,SSet.comp_const,SSet.comp_const]
    rfl
  let l := a ≫ (left A).hom ≫ second
  have l₀ : ι₀ ≫ l = SSet.const (fixed x) := by
    rw [← Category.assoc,a₀,← Category.assoc,identity_over,Category.assoc,row_second,Category.comp_id]
  have l₁ : ι₁ ≫ l = SSet.const (fixed x) := by
    rw [← Category.assoc,a₁,← Category.assoc]
    have e : reverse z ≫ (left A).hom = SSet.const (fixed x) ≫ row A x := by
      change reverse z ≫ opFunctor.map (T A).hom = _
      rw [reverse,Category.assoc,← opFunctor.map_comp,hz]
      exact index_op x
    rw [e,Category.assoc,row_second,Category.comp_id]
  obtain ⟨k,hk⟩ := as_arrow l l₀
  refine ⟨k,?_,a,?_,a₀,a₁⟩
  · rw [← hk,ι₁_comp_assoc,path_one] at l₁
    exact l₁
  · rw [← Category.assoc,hk]
    unfold l
    simpa only [Category.assoc] using (factor x (u:=a ≫ (left A).hom)
      (by rw [Category.assoc]; exact hs')).symm


end
end RSTT.NormalizedYoneda
