import TriangulatedModel.CrispBoxes

/-!
# Axiom 8 in the split model with flat parameters

Name a crisp family by a map from the locked context into the fixed
display parameters. The representing type has a small code. The
counit acts on the corresponding ordinary function family. The
comparison of small boxes carries introduced terms to the introduced
composite and its equivalence proof is strictly stable under substitution.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory

namespace Crisp
open Universe.Split Context
variable {K : SSet.{u+1}} {Γ Δ : Cubes.{u+1}} (n : ℕ)
    (D A : Fam K) (hD : Universe.HasCode D.hom) (hA : Universe.HasCode A.hom)

def display (B : Fam K) (h : Universe.HasCode B.hom) : Display.{u+1} :=
  ⟨_,_,B.hom,((Universe.recognized _).mp h).2⟩

theorem bounded (B : Fam K) (h : Universe.HasCode B.hom) : (display B h).Bounded :=
  ((Universe.recognized _).mp h).1

abbrev factor (B : Fam K) (h : Universe.HasCode B.hom) : Replacement (raw B) :=
  Locked.boundedFactor .flat (display B h) (bounded B h)

theorem factor_bound (B : Fam K) (h : Universe.HasCode B.hom) :
    Universe.IsSmall (factor B h).q.hom :=
  Locked.bounded_box .flat (display B h) (bounded B h)

include hD hA in
theorem src_code : Universe.HasCode (src n D A).hom := maps_code D _ hD (R_code n A hA)

include hD hA in
theorem tgt_code : Universe.HasCode (tgt n D A).hom := maps_code _ A (P_code n D hD) hA

variable (x : shapeLock.obj Γ ⟶ constant.obj K)

def represented : Family (shapeLock.obj Γ) := ⟨display _ (R_code n A hA),x⟩

def representation : (universeType (shapeLock.obj Γ)).Value :=
  (represented n A hA x).classify (bounded _ (R_code n A hA))

theorem representation_subst (f : Δ ⟶ Γ) :
    representation n A hA (shapeLock.map f ≫ x) =
      change (representation n A hA x) (shapeLock.map f) :=
  (represented n A hA x).classify_pull _ _

def domain : Family (shapeLock.obj Γ) := ⟨display _ (src_code n D A hD hA),x⟩

def codomain : Family (shapeLock.obj Γ) := ⟨display _ (tgt_code n D A hD hA),x⟩

def compose (z : (domain n D A hD hA x).Value) : (codomain n D A hD hA x).Value :=
  ⟨z.val ≫ (ordinary n D A).left,by
    change (_ ≫ _) ≫ (tgt n D A).hom = _
    rw [Category.assoc,Over.w]
    exact z.2⟩

abbrev sourceBox :=
  Locked.boxAt .flat (domain n D A hD hA x) (factor _ (src_code n D A hD hA))
abbrev targetBox :=
  Locked.boxAt .flat (codomain n D A hD hA x) (factor _ (tgt_code n D A hD hA))

abbrev comparison :=
  forward n D A (factor _ (src_code n D A hD hA)) (factor _ (tgt_code n D A hD hA))

def applyBox (z : (sourceBox n D A hD hA x).Value) : (targetBox n D A hD hA x).Value :=
  ⟨z.val ≫ (comparison n D A hD hA).left,by
    change (_ ≫ _) ≫ (factor _ (tgt_code n D A hD hA)).q.hom = _
    rw [Category.assoc,Over.w]
    exact z.2⟩

theorem apply_intro (z : (domain n D A hD hA x).Value) :
    applyBox n D A hD hA x (Locked.introAt .flat (domain n D A hD hA x) (factor _ (src_code n D A hD hA)) z) =
      Locked.introAt .flat (codomain n D A hD hA x) (factor _ (tgt_code n D A hD hA)) (compose n D A hD hA x z) := by
  apply Subtype.ext
  let S := factor _ (src_code n D A hD hA)
  let T := factor _ (tgt_code n D A hD hA)
  have w : S.i.left ≫ (comparison n D A hD hA).left =
      discrete.map (ordinary n D A).left ≫ T.i.left :=
    congrArg (fun t => Over.Hom.left t) (forward_beta n D A S T)
  change (shapeDiscrete.homEquiv _ _ z.val ≫ S.i.left) ≫ (comparison n D A hD hA).left =
    shapeDiscrete.homEquiv _ _ (z.val ≫ (ordinary n D A).left) ≫ T.i.left
  rw [Category.assoc,w,Adjunction.homEquiv_naturality_right,Category.assoc]

theorem proof_code : Universe.HasCode (Fibers.proof (comparison n D A hD hA)) :=
  (Universe.recognized _).mpr
    ⟨Universe.small_isEquiv (factor_bound _ (src_code n D A hD hA))
      (factor_bound _ (tgt_code n D A hD hA)) _, Fibers.proof_fibration _⟩

def witnessType : Family Γ :=
  ⟨⟨_,_,Fibers.proof (comparison n D A hD hA),Fibers.proof_fibration _⟩,
    shapeDiscrete.homEquiv _ _ x⟩

theorem witness_bound : (witnessType n D A hD hA x).d.Bounded :=
  ((Universe.recognized _).mp (proof_code n D A hD hA)).1

theorem universal :
    ∃ w : constant.obj K ⟶ Fibers.isEquiv (comparison n D A hD hA),
      w ≫ Fibers.proof (comparison n D A hD hA) = 𝟙 _ :=
  (internal n D A _ _ (forward_beta n D A (factor _ (src_code n D A hD hA))
    (factor _ (tgt_code n D A hD hA))) (𝟙 _)).1

def witness : (witnessType n D A hD hA x).Value :=
  ⟨shapeDiscrete.homEquiv _ _ x ≫ (universal n D A hD hA).choose,by
    change (_ ≫ _) ≫ Fibers.proof (comparison n D A hD hA) = shapeDiscrete.homEquiv _ _ x
    rw [Category.assoc,(universal n D A hD hA).choose_spec]
    exact Category.comp_id (show Γ ⟶ constant.obj K from shapeDiscrete.homEquiv _ _ x)⟩

theorem witness_pull (f : Δ ⟶ Γ) :
    (witness n D A hD hA (shapeLock.map f ≫ x)).val =
      f ≫ (witness n D A hD hA x).val := by
  change shapeDiscrete.homEquiv _ _ (shapeLock.map f ≫ x) ≫ _ =
    f ≫ shapeDiscrete.homEquiv _ _ x ≫ _
  rw [Adjunction.homEquiv_naturality_left,Category.assoc]

theorem contractible : trivialFibrations _ (witnessType n D A hD hA x).projection :=
  (internal n D A _ _ (forward_beta n D A (factor _ (src_code n D A hD hA))
    (factor _ (tgt_code n D A hD hA))) (shapeDiscrete.homEquiv _ _ x)).2

end Crisp
end RSTT.Triangulated
