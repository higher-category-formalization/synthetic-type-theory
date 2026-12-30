import NormalizedYoneda.Action

/-! Normalize a comparison on the entire twisted arrow object.
No assumption about the center of the index is used. -/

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
variable {B : SSet.{u}} {P Q R : Over B}

def Vertical (f g : P ⟶ Q) := Motion Q.hom (base P.hom) f.left g.left

namespace Vertical

variable {f g h : P ⟶ Q}

theorem post (a : Vertical f g) (k : Q ⟶ R) : Vertical (f ≫ k) (g ≫ k) := by
  obtain ⟨H,t,l,r⟩ := a
  exact ⟨H ≫ k.left,by rw [Category.assoc,k.w,t],by rw [← Category.assoc,l,Over.comp_left],
    by rw [← Category.assoc,r,Over.comp_left]⟩

theorem pre (a : Vertical f g) (k : R ⟶ P) : Vertical (k ≫ f) (k ≫ g) := by
  have t := TwistedTransfer.Laws.change k.left a
  rw [base,whiskerRight_fst_assoc,k.w] at t
  exact t

theorem ofOver (a : SimplicialHomotopicOver f g) : Vertical f g := by
  obtain ⟨H,t⟩ := a
  exact ⟨H.h,t,H.h₀,H.h₁⟩

theorem symm (a : Vertical f g) (hp : rightFibrations Q.hom) : Vertical g f := by
  have j := stationary (p := Q.hom) g.left
  rw [g.w] at j
  have t := common_end hp j a
  rw [g.w] at t
  exact t

theorem trans (a : Vertical f g) (b : Vertical g h) (hp : rightFibrations Q.hom) :
    Vertical f h := by
  have t := common_end hp a (symm b hp)
  rw [f.w] at t
  exact t

end Vertical

variable {K C : SSet.{u}} (J : K ⟶ C)

theorem vertical_of_fst {s t : Test J ⟶ Family J}
    (h : Motion (twistedArrowProjection C)
      (base (pointMap J ≫ pair J)) (s.left ≫ forget J) (t.left ≫ forget J)) :
    Vertical s t := by
  obtain ⟨u,hu,h₀,h₁⟩ := h
  have w : u ≫ twistedArrowProjection C = base (pointMap J) ≫ pair J := by
    rw [hu,base,base,Category.assoc]
  refine ⟨pullback.lift _ _ w,pullback.lift_snd _ _ _,?_,?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc,pullback.lift_fst,h₀]
    · erw [Category.assoc,pullback.lift_snd,base,← Category.assoc,ι₀_fst,Category.id_comp]
      exact s.w.symm
  · apply pullback.hom_ext
    · rw [Category.assoc,pullback.lift_fst,h₁]
    · erw [Category.assoc,pullback.lift_snd,base,← Category.assoc,ι₁_fst,Category.id_comp]
      exact t.w.symm

variable [C.Quasicategory]

theorem family_right : rightFibrations (Family J).hom :=
  rightFibrations.pullback_snd _ _ (rightFibrations_twistedArrowProjection C)

theorem adjust [K.Quasicategory] (s : Test J ⟶ Family J) :
    ∃ k : Family J ⟶ Family J, Vertical s (universal J ≫ k) := by
  obtain ⟨e,h⟩ := read J s
  have b : ι₁ ≫ (Family J).hom ▷ Δ[1] ≫ line J e =
      forget J ≫ twistedArrowProjection C := by
    rw [ι₁_comp_assoc,line_end]
    exact pullback.condition.symm
  obtain ⟨u,hu⟩ := backward (rightFibrations_twistedArrowProjection C) b
  have w : u ≫ twistedArrowProjection C = (Family J).hom ≫ pair J := by
    rw [← (motion_endpoints hu).1,ι₀_comp_assoc,line_start]
  let k : Family J ⟶ Family J := Over.homMk (pullback.lift _ _ w) (pullback.lift_snd _ _ _)
  have m : Motion (twistedArrowProjection C)
      (pointMap J ▷ Δ[1] ≫ line J e) (along J e) (idSection J) :=
    ⟨_,action_over J e,action_start J e,action_end J e⟩
  have q := TwistedTransfer.Laws.change (universal J).left hu
  rw [← MonoidalCategory.comp_whiskerRight_assoc,Over.w,universal_fst] at q
  have r := common_end (rightFibrations_twistedArrowProjection C) m q
  have b₀ : along J e ≫ twistedArrowProjection C = pointMap J ≫ pair J := by
    rw [← (motion_endpoints m).1,ι₀_comp_assoc,line_start]
  rw [b₀] at r
  have h₁ : along J e ≫ twistedArrowProjection C = (Test J).hom ≫ pair J := b₀
  let j : Test J ⟶ Family J := Over.homMk (pullback.lift _ _ h₁) (pullback.lift_snd _ _ _)
  have hj : j.left ≫ forget J = along J e := pullback.lift_fst _ _ _
  have hk : k.left ≫ forget J = u := pullback.lift_fst _ _ _
  refine ⟨k,Vertical.trans (g := j) ?_ ?_ (family_right J)⟩
  · apply vertical_of_fst
    rwa [hj]
  · apply vertical_of_fst
    rw [hj,Over.comp_left,Category.assoc,hk]
    exact r

/-- An actual extension up to fiberwise homotopy of any coherent
choice of elements in a family equivalent over the product. -/
theorem extend [K.Quasicategory] {D : Over (K ⨯ C.op)} (hd : rightFibrations D.hom)
    (m : Family J ⟶ D) (hm : HasSimplicialHomotopyInverseOver m) (d : Test J ⟶ D) :
    ∃ m' : Family J ⟶ D, Vertical (universal J ≫ m') d := by
  obtain ⟨n,_,hn⟩ := hm
  obtain ⟨k,hk⟩ := adjust J (d ≫ n)
  refine ⟨k ≫ m, ?_⟩
  rw [← Category.assoc]
  refine Vertical.trans ((hk.symm (family_right J)).post m) ?_ hd
  simpa only [Category.assoc,Category.comp_id] using (Vertical.ofOver hn).pre d

end
end RSTT.NormalizedYoneda
