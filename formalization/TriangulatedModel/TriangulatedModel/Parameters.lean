import TriangulatedModel.Substitution
import TriangulatedModel.UniversalProduct

/-!
# Parameters for a dependent pair of local universes

The first parameter chooses a fiber of D. The second names a fiber of C
for every element of that first fiber. The same parameter object is used
for both dependent products and dependent sums.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] kanQuillenModelCategory

namespace Display
variable (D C : Display.{u})

abbrev choice : D.E ⨯ C.V ⟶ D.E := prod.fst
abbrev params := Products.object D.p (choice D C)
abbrev base := Products.display D.p (choice D C)
abbrev input := pullback.fst (base D C) D.p
abbrev coord := pullback.snd (base D C) D.p
abbrev read := Products.ev D.p (choice D C) ≫ prod.snd
abbrev output := pullback.fst (read D C) C.p
abbrev result := pullback.snd (read D C) C.p

instance input_fib : Fibration (input D C) :=
  (fibration_iff _).mpr ((fibrations _).of_isPullback
    (IsPullback.of_hasPullback (base D C) D.p).flip (mem_fibrations _))

instance output_fib : Fibration (output D C) :=
  (fibration_iff _).mpr ((fibrations _).of_isPullback
    (IsPullback.of_hasPullback (read D C) C.p).flip (mem_fibrations _))

def pi : Display.{u} :=
  ⟨_,_,Products.display (input D C) (output D C),Products.fibration _ _⟩

def sigma : Display.{u} := ⟨_,_,output D C ≫ input D C,by infer_instance⟩

def identity : Display.{u} :=
  ⟨_,_,Identity.eval D.p,Identity.fibration _ _ _ _⟩

end Display

namespace Family
variable {Γ Δ : Cubes.{u}} (A : Family Γ) (C : Family A.total)

theorem parameters : ∃! z : Γ ⟶ Display.params A.d C.d, z ≫ Display.base A.d C.d = A.name ∧
    ∃ k, k ≫ Display.input A.d C.d = A.projection ≫ z ∧ k ≫ Display.coord A.d C.d = A.coord ∧
      k ≫ Products.ev A.d.p (Display.choice A.d C.d) = prod.lift A.coord C.name := Products.universal A.d.p (Display.choice A.d C.d)
  A.square (prod.lift A.coord C.name) (prod.lift_fst _ _)

def encode : Γ ⟶ Display.params A.d C.d := (A.parameters C).exists.choose

theorem encode_base : A.encode C ≫ Display.base A.d C.d = A.name :=
  (A.parameters C).exists.choose_spec.1

def input : A.total ⟶ pullback (Display.base A.d C.d) A.d.p :=
  (A.parameters C).exists.choose_spec.2.choose

@[reassoc] theorem input_fst : A.input C ≫ Display.input A.d C.d = A.projection ≫ A.encode C :=
  (A.parameters C).exists.choose_spec.2.choose_spec.1

@[reassoc] theorem input_snd : A.input C ≫ Display.coord A.d C.d = A.coord :=
  (A.parameters C).exists.choose_spec.2.choose_spec.2.1

@[reassoc] theorem input_ev : A.input C ≫ Products.ev A.d.p (Display.choice A.d C.d) =
    prod.lift A.coord C.name := (A.parameters C).exists.choose_spec.2.choose_spec.2.2

@[reassoc] theorem input_read : A.input C ≫ Display.read A.d C.d = C.name := by
  rw [Display.read,input_ev_assoc,prod.lift_snd]

theorem input_square :
    IsPullback (A.input C) A.projection (Display.input A.d C.d) (A.encode C) := by
  refine IsPullback.of_right ?_ (A.input_fst C)
    (IsPullback.of_hasPullback (Display.base A.d C.d) A.d.p).flip
  change IsPullback (A.input C ≫ Display.coord A.d C.d) A.projection A.d.p
    (A.encode C ≫ Display.base A.d C.d)
  rw [input_snd,encode_base]
  exact A.square

theorem encode_pull (f : Δ ⟶ Γ) :
    (A.pull f).encode (C.pull (A.lift f)) = f ≫ A.encode C := by
  let h := (A.pull f).parameters (C.pull (A.lift f))
  refine h.unique h.exists.choose_spec ⟨?_,A.lift f ≫ A.input C,?_,?_,?_⟩
  · change (f ≫ A.encode C) ≫ Display.base A.d C.d = _
    rw [Category.assoc, encode_base]; rfl
  · change (_ ≫ _) ≫ Display.input A.d C.d = _
    rw [Category.assoc,input_fst,lift_projection_assoc]
  · change (_ ≫ _) ≫ Display.coord A.d C.d = _
    rw [Category.assoc,input_snd,lift_coord]
  · change (_ ≫ _) ≫ Products.ev A.d.p (Display.choice A.d C.d) = _
    rw [Category.assoc,input_ev,Limits.prod.comp_lift,lift_coord]; rfl

theorem input_pull (f : Δ ⟶ Γ) :
    (A.pull f).input (C.pull (A.lift f)) = A.lift f ≫ A.input C := by
  apply pullback.hom_ext
  · change (A.pull f).input _ ≫ Display.input (A.pull f).d (C.pull (A.lift f)).d =
      _ ≫ Display.input A.d C.d
    rw [input_fst,encode_pull,Category.assoc,input_fst,lift_projection_assoc]
  · change (A.pull f).input _ ≫ Display.coord (A.pull f).d (C.pull (A.lift f)).d =
      _ ≫ Display.coord A.d C.d
    rw [input_snd,Category.assoc,input_snd,lift_coord]

def pi : Family Γ := ⟨Display.pi A.d C.d,A.encode C⟩
def sigma : Family Γ := ⟨Display.sigma A.d C.d,A.encode C⟩
def identity (a b : A.Value) : Family Γ :=
  ⟨Display.identity A.d,pullback.lift a.val b.val (a.2.trans b.2.symm)⟩

theorem pi_pull (f : Δ ⟶ Γ) :
    (A.pull f).pi (C.pull (A.lift f)) = (A.pi C).pull f :=
  congrArg (Family.mk (A.pi C).d) (A.encode_pull C f)

theorem sigma_pull (f : Δ ⟶ Γ) :
    (A.pull f).sigma (C.pull (A.lift f)) = (A.sigma C).pull f :=
  congrArg (Family.mk (A.sigma C).d) (A.encode_pull C f)

theorem identity_pull (a b : A.Value) (f : Δ ⟶ Γ) :
    (A.pull f).identity (substitute a f) (substitute b f) = (A.identity a b).pull f := by
  dsimp only [identity,pull,substitute]
  apply congrArg (Family.mk (Display.identity A.d))
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc,pullback.lift_fst]
  · rw [pullback.lift_snd, Category.assoc,pullback.lift_snd]

end Family
end RSTT.Triangulated.Context
