import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import LeanFormalizations.CompleteSegalSpaces.Reedy

/-!
# Reedy fibrations between vertically discrete diagrams

The matching object is a horizontal weighted limit. When the vertical
operators are invertible, the same is true in each such limit. For the
relative matching object, uniqueness on its two projections suffices.
-/
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.Split.NerveReedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000


def Discrete (X : SSet.{u}) : Prop :=
  ∀ {d e : SimplexCategoryᵒᵖ} (j : d ⟶ e), IsIso (X.map j)

def Vertical (X : SimplicialObject SSet.{u}) : Prop := ∀ d, Discrete (X.obj d)

def Discrete.iso {X : SSet.{u}} (h : Discrete X) :
    (SimplicialObject.const (Type u)).obj (X.obj (op ⦋0⦌)) ≅ X := by
  let t (d : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ d :=
    (SimplexCategory.const d.unop ⦋0⦌ 0).op
  letI (d : SimplexCategoryᵒᵖ) : IsIso (X.map (t d)) := h _
  refine NatIso.ofComponents (fun d => asIso (X.map (t d))) ?_
  intro d e j
  change 𝟙 _ ≫ X.map (t e) = X.map (t d) ≫ X.map j
  rw [Category.id_comp,← X.map_comp]
  congr 1


theorem weighted {X : SimplicialObject SSet.{u}} (h : Vertical X) (K : SSet.{u}) :
    Discrete (horizontalWeightedLimit X K) := by
  intro d e j
  let a : horizontalColumn X d ⟶ horizontalColumn X e :=
    Functor.whiskerLeft X ((evaluation SimplexCategoryᵒᵖ (Type u)).map j)
  let (i : SimplexCategoryᵒᵖ) : IsIso (a.app i) := h i j
  let : IsIso a := NatIso.isIso_of_isIso_app _
  exact (CategoryTheory.isIso_iff_bijective _).mpr ((asIso a).homToEquiv (Z := K)).bijective

def Separated (X : SSet.{u}) : Prop :=
  ∀ {n : ℕ} (i : Fin (n+2)) {f g : (Δ[n+1] : SSet.{u}) ⟶ X},
    Λ[n+1,i].ι ≫ f = Λ[n+1,i].ι ≫ g → f = g

theorem Discrete.separated {X : SSet.{u}} (h : Discrete X) : Separated X := by
  intro n i f g e
  apply (cancel_mono h.iso.inv).mp
  have w : Λ[n+1,i].ι ≫ (f ≫ h.iso.inv) = Λ[n+1,i].ι ≫ (g ≫ h.iso.inv) := by
    rw [← Category.assoc,e,Category.assoc]
  rw [SSet.stdSimplex.hom_to_const_eq (f ≫ _),SSet.stdSimplex.hom_to_const_eq (g ≫ _)] at w ⊢
  rw [SSet.comp_const,SSet.comp_const] at w
  exact congrArg SSet.const (ConcreteCategory.congr_hom (congr_app w (op ⦋0⦌))
    (SSet.horn.distinguishedVertex i))

theorem Separated.pull {A B X : SSet.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (ha : Separated A) (hb : Separated B) : Separated (pullback a b) := by
  intro n i f g e
  apply pullback.hom_ext
  · apply ha i
    rw [← Category.assoc,e,Category.assoc]
  · apply hb i
    rw [← Category.assoc,e,Category.assoc]

theorem kan {U V : SSet.{u}} (p : U ⟶ V) (h : Discrete U) (t : Separated V) :
    Fibration p := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  constructor
  intro top bottom sq
  let v := top ≫ h.iso.inv
  let x : U.obj (op ⦋0⦌) := v.app _ (SSet.horn.distinguishedVertex i)
  let lift : (Δ[n+1] : SSet.{u}) ⟶ U :=
    SSet.const (Y := (SimplicialObject.const (Type u)).obj _) x ≫ h.iso.hom
  have a : Λ[n+1,i].ι ≫ lift = top := by
    dsimp only [lift]
    rw [← Category.assoc,SSet.comp_const,← SSet.horn.hom_to_const_eq i v]
    exact (Category.assoc top h.iso.inv h.iso.hom).trans
      ((congrArg (top ≫ ·) h.iso.inv_hom_id).trans (Category.comp_id _))
  refine CommSq.HasLift.mk' ⟨lift,a,t i ?_⟩
  rw [← Category.assoc,a,sq.w]

theorem base {X : SimplicialObject SSet.{u}} (h : Vertical X) : IsReedyFibrant X :=
  fun n => kan _ (h _) (Discrete.separated (weighted h ∂Δ[n]))

theorem projection {X Y : SimplicialObject SSet.{u}} (p : X ⟶ Y)
    (h : Vertical X) (k : Vertical Y) : IsReedyFibration p :=
  fun n => kan _ (h _) (Separated.pull _ _ (Discrete.separated (weighted h ∂Δ[n])) (Discrete.separated (k _)))

end
end RSTT.Simplicial.Split.NerveReedy
