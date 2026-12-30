import FinLifts.Colors
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveAdjunction

/-!
# Reedy fibrations on classifying diagrams

Both projections lift the walking isomorphism. This permits a comparison
of strict arity fibers over the complete Segal space of finite pointed sets.
-/

namespace RSTT.FinLifts.Classifying
open CategoryTheory Limits HigherToposTheory.NerveSimplices
open ClassifyingDiagram ClassifyingDiagram.FinGeometry Simplicial.Transfer.FinStar
open LeanFormalizations.CompleteSegalSpaces
open scoped _root_.Simplicial
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 230000

variable {q : Prop} {A : Type} [AddCommGroup A]
    {C D : Type} [SmallCategory C] [SmallCategory D]

theorem bijective {R S : Pointed.Size} (e : R ≅ S) : Inert e.hom := by
  let f : Based R.count S.count := e.hom
  let g : Based S.count R.count := e.inv
  have l (i : V R.count) : g.act (f.act i) = i :=
    congrArg (fun u : Based R.count R.count => u.act i) e.hom_inv_id
  have r (j : V S.count) : f.act (g.act j) = j :=
    congrArg (fun u : Based S.count S.count => u.act j) e.inv_hom_id
  exact fun j _ => ⟨g.act j,r j, fun i h => (l i).symm.trans (congrArg g.act h)⟩

def transport (X : ListObj q A) {S : Pointed.Size} (e : (forget q A).obj X ≅ S) :
    X ≅ direct X e.hom where
  hom := lift X (f := e.hom) (.inr (bijective e))
  inv := (⟨e.inv,0,.inr (bijective e.symm),by
    change push e.inv (push e.hom X.color) ≤ X.color
    rw [← push_seq]
    exact (congrArg (fun f : Based X.arity X.arity => push f X.color)
      e.hom_inv_id).le.trans (push_id _).le⟩ : Op (direct X e.hom) X)
  hom_inv_id := Op.ext e.hom_inv_id (by
    change push e.inv (0 : Labels A S.count) + 0 = 0
    rw [push_zero,add_zero])
  inv_hom_id := Op.ext e.inv_hom_id (by
    change push e.hom (0 : Labels A X.arity) + 0 = 0
    rw [push_zero,add_zero])

theorem walking {x y : C} (e : x ≅ y) (F : C ⥤ D) :
    WalkingIso.fromIso.{0} e ⋙ F = WalkingIso.fromIso (F.mapIso e) := by
  apply WalkingIso.equiv.injective
  rfl

theorem represents (f : SSet.coherentIso.{0} ⟶ nerve C) :
    ∃ (x y : C) (e : x ≅ y), nerveMap (WalkingIso.fromIso.{0} e) = f := by
  let E : (WalkingIso.{0} ⥤ C) ≃ (SSet.coherentIso.{0} ⟶ nerve C) :=
    (Cat.Hom.equivFunctor (Cat.of WalkingIso.{0}) (Cat.of C)).symm.trans
      nerveFunctor.fullyfaithful.homEquiv
  obtain ⟨F,rfl⟩ := E.surjective f
  obtain ⟨⟨x,y,e⟩,rfl⟩ := WalkingIso.equiv.symm.surjective F
  exact ⟨x,y,e,rfl⟩

theorem isofibration (q : Prop) (A : Type) [AddCommGroup A] :
    SSet.quasicategoryIsofibrations (p q A) := by
  refine (SSet.quasicategoryIsofibrations_iff _).2 ⟨inner q A,⟨?_⟩⟩
  intro x f sq
  obtain ⟨X,rfl⟩ := point_surjective x
  obtain ⟨R,S,e,rfl⟩ := represents f
  have e0 : (forget q A).obj X = R :=
    point_injective ((point_map _ _).symm.trans (sq.w.trans
      (point_map (WalkingIso.fromIso e) WalkingIso.zero)))
  subst R
  refine CommSq.HasLift.mk' ⟨nerveMap (WalkingIso.fromIso (transport X e)),
    point_map _ WalkingIso.zero,?_⟩
  change nerveMap (WalkingIso.fromIso (transport X e) ⋙ forget q A) = _
  rw [walking]
  have eq : (forget q A).mapIso (transport X e) = e := Iso.ext rfl
  rw [eq]

theorem reedy (q : Prop) (A : Type) [AddCommGroup A] :
    IsReedyFibration (onFunctor (forget q A)) :=
  coherentNerve_isReedyFibration_of_quasicategoryIsofibrations (isofibration q A)

/-- A pullback on the full bisimplicial sets. The bottom left corner is
the image of a terminal simplicial set under the coherent nerve. -/
theorem arity (q : Prop) (A : Type) [AddCommGroup A] (n : ℕ) :
    IsPullback (onFunctor (Palette.enter q A n))
      (coherentNerve.map (SSet.stdSimplex.isTerminalObj₀.from _))
      (onFunctor (forget q A))
      (coherentNerve.map (SSet.const
        (ComposableArrows.mk₀ (⟨n⟩ : Pointed.Size)) : Δ[0] ⟶ _)) := by
  let : PreservesLimits coherentNerve.{0} := coherentNerveAdjunction.rightAdjoint_preservesLimits
  exact (Palette.fiber q A n).map coherentNerve

end
end RSTT.FinLifts.Classifying
