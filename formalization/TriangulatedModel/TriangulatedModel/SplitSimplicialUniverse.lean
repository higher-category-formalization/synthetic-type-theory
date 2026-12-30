import TriangulatedModel.SimplicialClassifier

/-!
# The small simplicial universe in split comprehension

Form the dependent sum with the actual split universe, decoding and
simpliciality operations. Its comprehension is the constant family
of the classifier. The representing equivalence respects the two
projections and ordinary substitutions.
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


namespace Context.SimplicialUniverse
open Simplicial.Codes
variable (Γ : Cubes.{u+1})

abbrev names := universeType Γ
abbrev evidence := (decode (code (names Γ).coord)).isSimp
abbrev type := (names Γ).sigma (evidence Γ)

abbrev firstDisplay := Display.input (names Γ).d (evidence Γ).d
abbrev secondDisplay := Display.output (names Γ).d (evidence Γ).d
abbrev result := Display.result (names Γ).d (evidence Γ).d
abbrev classify : (type Γ).total ⟶ space := (type Γ).coord ≫ result Γ

theorem equation : ((type Γ).coord ≫ secondDisplay Γ) ≫ firstDisplay Γ =
    (type Γ).projection ≫ (names Γ).encode (evidence Γ) :=
  (Category.assoc _ _ _).trans (type Γ).square.w

def underlying := ((names Γ).input_square (evidence Γ)).lift _ _ (equation Γ)

theorem underlying_input : underlying Γ ≫ (names Γ).input (evidence Γ) =
    (type Γ).coord ≫ secondDisplay Γ := IsPullback.lift_fst _ _ _ _

theorem underlying_base : underlying Γ ≫ (names Γ).projection = (type Γ).projection :=
  IsPullback.lift_snd _ _ _ _

theorem term_square :
    IsPullback (type Γ).coord (underlying Γ) (secondDisplay Γ) ((names Γ).input (evidence Γ)) := by
  refine IsPullback.of_bot ?_ (underlying_input Γ).symm ((names Γ).input_square (evidence Γ))
  rw [underlying_base]
  exact (type Γ).square

theorem classifier_square :
    IsPullback (classify Γ) (underlying Γ) forget (names Γ).coord := by
  have h : IsPullback (result Γ) (secondDisplay Γ) (evidence Γ).d.p
      (Display.read (names Γ).d (evidence Γ).d) :=
    (IsPullback.of_hasPullback _ _).flip
  have w := (term_square Γ).paste_horiz h
  rw [Family.input_read] at w
  exact w

theorem constant :
    IsPullback (classify Γ) (type Γ).projection (terminal.from space) (terminal.from Γ) := by
  have w := (classifier_square Γ).paste_vert (names Γ).square
  rw [underlying_base] at w
  exact w.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _)

theorem simplicial : Nonempty (type Γ).isSimp.Value := by
  have := space_fib.{u}
  exact ((type Γ).isSimp_iff).mpr (Reflect.pull (constant Γ)
    ((Reflect.over_terminal _).mpr Simplicial.Codes.simplicial))

abbrev point (a : (type Γ).Value) : Γ ⟶ space :=
  ((names Γ).second (evidence Γ) a).val

theorem forget_point (a : (type Γ).Value) :
    point Γ a ≫ forget = ((names Γ).first (evidence Γ) a).val := by
  refine (((names Γ).second (evidence Γ) a).2).trans ?_
  exact (names Γ).graph_coord _

def ofPoint (f : Γ ⟶ space) : (type Γ).Value :=
  (names Γ).pack (evidence Γ) (code (f ≫ forget))
    ⟨f,((names Γ).graph_coord (code (f ≫ forget))).symm⟩

theorem point_ofPoint (f : Γ ⟶ space) : point Γ (ofPoint Γ f) = f :=
  (names Γ).second_beta _ _ _

theorem point_injective : Function.Injective (point Γ) := by
  intro a b h
  have eq : (type Γ).graph a = (type Γ).graph b := by
    apply (constant Γ).hom_ext
    · rw [classify,Family.graph_coord_assoc,Family.graph_coord_assoc]
      exact h
    · rw [Family.graph_projection,Family.graph_projection]
  exact Subtype.ext (((type Γ).graph_coord a).symm.trans
    ((congrArg (· ≫ (type Γ).coord) eq).trans ((type Γ).graph_coord b)))

def terms : (type Γ).Value ≃ (Γ ⟶ space) where
  toFun := point Γ
  invFun := ofPoint Γ
  left_inv _ := point_injective Γ (point_ofPoint Γ _)
  right_inv := point_ofPoint Γ

end Context.SimplicialUniverse
end RSTT.Triangulated
