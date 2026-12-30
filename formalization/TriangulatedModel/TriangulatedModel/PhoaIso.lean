import TriangulatedModel.Phoa

/-! # The endpoint map is an isomorphism onto the represented two-simplex -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory

namespace A2.Phoa
open MonoidalCategory CartesianMonoidalCategory

variable {X Y : Cubes.{u}}

abbrev maps : Cubes.{u} := power.obj interval

def endpoints : maps.{u} ⟶ twoSimplex :=
  rank (eval (𝟙 _) (hi _)) (eval (𝟙 _) (lo _))

@[reassoc] theorem first_endpoint :
    endpoints.{u} ≫ upper = eval (𝟙 _) (hi _) := by
  rw [endpoints,rank_first]
  have e := (meetComm _ _).trans (at_top (𝟙 maps.{u}))
  exact (congrArg (join (eval (𝟙 maps) (hi _))) e.symm).trans (joinAbsorb _ _)

@[reassoc] theorem second_endpoint :
    endpoints.{u} ≫ lowerCut = eval (𝟙 _) (lo _) := by
  rw [endpoints,rank_second,meetComm,at_top]

def polynomial (a b : X ⟶ interval) : X ⟶ maps :=
  Power.curry (join (fst _ _ ≫ a) (meet (fst _ _ ≫ b) (snd _ _)))

theorem polynomial_eval (a b i : X ⟶ interval) :
    eval (polynomial a b) i = join a (meet b i) := by
  rw [eval,polynomial,Power.uncurry_curry,join_pull,meet_pull,lift_snd,lift_fst_assoc,lift_fst_assoc,
    Category.id_comp,Category.id_comp]

theorem bottom (a b : X ⟶ interval) : eval (polynomial a b) (lo _) = a := by
  rw [polynomial_eval,meetComm,botLe]
  ext P d x
  exact sup_bot_eq (read a P d x)

theorem top (a b : X ⟶ interval) (e : meet a b = a) :
    eval (polynomial a b) (hi _) = b := by
  rw [polynomial_eval,leTop,joinComm]
  exact (congrArg (join b) ((meetComm _ _).trans e).symm).trans (joinAbsorb _ _)

theorem finish (f : X ⟶ maps) : f ≫ endpoints ≫ upper = eval f (hi _) := by
  rw [first_endpoint]
  exact (eval_pull (𝟙 _) (hi _) f).symm.trans (by rw [Category.comp_id]; rfl)

theorem start (f : X ⟶ maps) : f ≫ endpoints ≫ lowerCut = eval f (lo _) := by
  rw [second_endpoint]
  exact (eval_pull (𝟙 _) (lo _) f).symm.trans (by rw [Category.comp_id]; rfl)

theorem recover (f : X ⟶ maps) :
    polynomial (eval f (lo _)) (eval f (hi _)) = f :=
  ext (bottom _ _) (top _ _ (at_top f))

def iso : maps.{u} ≅ twoSimplex where
  hom := endpoints
  inv := polynomial lowerCut upper
  hom_inv_id := by
    have h : endpoints.{u} ≫ polynomial lowerCut upper =
        polynomial (endpoints ≫ lowerCut) (endpoints ≫ upper) := rfl
    rw [h,first_endpoint,second_endpoint,recover]
  inv_hom_id := by
    apply cuts_ext
    · rw [Category.assoc,finish,top _ _ ordered_cuts,Category.id_comp]
    · rw [Category.assoc,start,bottom,Category.id_comp]

end A2.Phoa
end RSTT.Triangulated.Context
