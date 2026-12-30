import TriangulatedModel.Comprehension

/-!
# Substitution under arbitrary binders

The comprehension laws calculate the two coordinates of the lifted
substitution. The pullback property for every telescope follows from
the common CwF result. Every such projection is an injective fibration.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
open Semantics
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
attribute [local instance] kanQuillenModelCategory

variable {Γ Δ Θ Ξ : Cubes.{u}}

namespace Family
variable (A : Family Γ)

def var : (A.pull A.projection).Value := ⟨A.coord,A.square.w⟩

def lift (f : Δ ⟶ Γ) : (A.pull f).total ⟶ A.total := model.lift A f _ rfl

@[reassoc] theorem lift_projection (f : Δ ⟶ Γ) :
    A.lift f ≫ A.projection = (A.pull f).projection ≫ f :=
  model.p_lift (A := A) (f := f) rfl

@[reassoc] theorem lift_coord (f : Δ ⟶ Γ) :
    A.lift f ≫ A.coord = (A.pull f).coord :=
  eq_of_heq (Element.mk.inj (model.q_lift (A := A) (f := f) rfl)).2

theorem lift_square (f : Δ ⟶ Γ) :
    IsPullback (A.lift f) (A.pull f).projection A.projection f := by
  refine IsPullback.of_right ?_ (A.lift_projection f) A.square
  rw [lift_coord]
  exact (A.pull f).square

def graph (a : A.Value) : Γ ⟶ A.total := pullback.lift (𝟙 _) a.val
  ((Category.id_comp _).trans a.2.symm)

@[reassoc] theorem graph_projection (a : A.Value) : A.graph a ≫ A.projection = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc] theorem graph_coord (a : A.Value) : A.graph a ≫ A.coord = a.val :=
  pullback.lift_snd _ _ _

theorem graph_eq (a : A.Value) : A.graph a = (model.graph (term a)).val := by
  apply A.square.hom_ext
  · rw [graph_coord]
    exact eq_of_heq (Element.mk.inj (model.q_pair A _ (term a).val
      ((term a).2.trans (model.subTy_id A).symm))).2.symm
  · rw [graph_projection]; exact (model.graph (term a)).2.symm

theorem graph_lift (a : A.Value) (f : Δ ⟶ Γ) :
    (A.pull f).graph (substitute a f) ≫ A.lift f = f ≫ A.graph a := by
  rw [graph_eq,graph_eq,term_substitute]
  exact model.lift_graph (term a) f

theorem variable_substitution (a : A.Value) (f : Δ ⟶ Γ) :
    f ≫ A.graph a = A.pair f (substitute a f) := by
  apply A.square.hom_ext
  · rw [Category.assoc,graph_coord,pair_coord]; rfl
  · rw [Category.assoc,graph_projection,Category.comp_id,pair_projection]

end Family

theorem cartesian {f : Δ ⟶ Γ} {p : Θ ⟶ Γ} {q : Ξ ⟶ Δ} {k : Ξ ⟶ Θ}
    (s : model.Cartesian f p q k) : IsPullback k q p f := by
  refine IsPullback.mk' s.comm ?_ ?_
  · intro W a b ha hb
    obtain ⟨t,_,_,uniq⟩ := s.factor (a ≫ q) (a ≫ k) (by
      change (a ≫ q) ≫ f = (a ≫ k) ≫ p
      rw [Category.assoc,Category.assoc,show k ≫ p = q ≫ f from s.comm])
    exact (uniq a rfl rfl).trans (uniq b hb.symm ha.symm).symm
  · intro W a b h
    obtain ⟨t,ht,kt,_⟩ := s.factor b a h.symm
    exact ⟨t,kt,ht⟩

theorem telescope_square (S : model.Tel Γ Θ) (f : Δ ⟶ Γ) :
    IsPullback (S.rebase f).map (S.rebase f).suffix.proj S.proj f :=
  cartesian (S.cartesian f)

theorem telescope_fibration {Θ : model.{u}.Con} (S : model.Tel Γ Θ) : Fibration S.proj := by
  induction S with
  | nil => exact inferInstanceAs (Fibration (𝟙 Γ))
  | snoc T D ih =>
    change Fibration (Family.projection D ≫ T.proj)
    infer_instance

theorem telescope_fibrant [IsFibrant Γ] (S : model.Tel Γ Θ) : IsFibrant Θ := by
  have := telescope_fibration S
  exact isFibrant_of_fibration S.proj

end RSTT.Triangulated.Context
