import TriangulatedModel.PathContext
import TriangulatedModel.SmallEquivalence

/-!
# A universe inside the split comprehension model

Names are terms of a constant family. Decoding a name is strictly
stable under substitution. For arbitrary small local displays we choose
the name at the display itself, once. The comparison with decoding is
an isomorphism of comprehensions, natural under every substitution.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
open Universe
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
attribute [local instance] kanQuillenModelCategory

namespace Display

def universeType : Display.{u+1} :=
  ⟨⊤_ Cubes.{u+1},U.{u},terminal.from _,Universe.fibrant⟩

def decoding : Display.{u+1} := ⟨_,_,generic.{u},Universe.fibration⟩

variable {D C : Display.{u+1}}

abbrev Bounded (D : Display.{u+1}) := Universe.IsSmall D.p

theorem decode_bounded : Bounded decoding.{u} := Universe.small

theorem Bounded.pi (hD : D.Bounded) (hC : C.Bounded) : (D.pi C).Bounded :=
  small_pi (small_pullback (IsPullback.of_hasPullback (D.base C) D.p).flip hD)
    (small_pullback (IsPullback.of_hasPullback (D.read C) C.p).flip hC)

theorem Bounded.sigma (hD : D.Bounded) (hC : C.Bounded) : (D.sigma C).Bounded :=
  small_comp (small_pullback (IsPullback.of_hasPullback (D.base C) D.p).flip hD)
    (small_pullback (IsPullback.of_hasPullback (D.read C) C.p).flip hC)

theorem Bounded.identity (hD : D.Bounded) : D.identity.Bounded := small_eval hD

theorem Bounded.paths (hD : D.Bounded) : D.paths.Bounded :=
  small_comp hD (small_comp (small_pullback (IsPullback.of_hasPullback D.p D.p).flip hD)
    (small_eval hD))

def name (D : Display.{u+1}) (h : D.Bounded) : D.V ⟶ U.{u} := (classify D.p h).choose
def tag (D : Display.{u+1}) (h : D.Bounded) : D.E ⟶ Total.{u} :=
  (classify D.p h).choose_spec.choose

theorem names (D : Display.{u+1}) (h : D.Bounded) :
    IsPullback (D.tag h) D.p generic (D.name h) := (classify D.p h).choose_spec.choose_spec

end Display

variable {Γ Δ : Cubes.{u+1}}

def universeType (Γ : Cubes.{u+1}) : Family Γ :=
  ⟨Display.universeType.{u},terminal.from Γ⟩

def code (x : Γ ⟶ U.{u}) : (universeType Γ).Value :=
  ⟨x,terminalIsTerminal.hom_ext _ _⟩

def decode (a : (universeType Γ).Value) : Family Γ := ⟨Display.decoding,a.val⟩

def change (a : (universeType Γ).Value) (f : Δ ⟶ Γ) : (universeType Δ).Value :=
  code (f ≫ a.val)

theorem universe_pull (f : Δ ⟶ Γ) : (universeType Γ).pull f = universeType Δ :=
  congrArg (Family.mk Display.universeType) (terminalIsTerminal.hom_ext _ _)

theorem decode_pull (a : (universeType Γ).Value) (f : Δ ⟶ Γ) :
    decode (change a f) = (decode a).pull f := rfl

namespace Family
variable (A : Family Γ) (h : A.d.Bounded)

def classify : (universeType Γ).Value := code (A.name ≫ A.d.name h)

theorem classify_pull (f : Δ ⟶ Γ) :
    (A.pull f).classify h = Context.change (A.classify h) f :=
  Subtype.ext (Category.assoc f A.name (A.d.name h))

theorem classified :
    IsPullback (A.coord ≫ A.d.tag h) A.projection generic (A.classify h).val :=
  A.square.paste_horiz (A.d.names h)

def comparison : A.total ≅ (decode (A.classify h)).total :=
  (A.classified h).flip.isoPullback

@[reassoc] theorem comparison_projection :
    (A.comparison h).hom ≫ (decode (A.classify h)).projection = A.projection :=
  (A.classified h).flip.isoPullback_hom_fst

@[reassoc] theorem comparison_coord :
    (A.comparison h).hom ≫ (decode (A.classify h)).coord = A.coord ≫ A.d.tag h :=
  (A.classified h).flip.isoPullback_hom_snd

def compareLift (f : Δ ⟶ Γ) :
    (decode ((A.pull f).classify h)).total ⟶ (decode (A.classify h)).total :=
  model.lift (decode (A.classify h)) f (decode ((A.pull f).classify h))
    (by rw [classify_pull,decode_pull]; rfl)

theorem comparison_natural (f : Δ ⟶ Γ) :
    A.lift f ≫ (A.comparison h).hom =
      ((A.pull f).comparison h).hom ≫ A.compareLift h f := by
  let e : decode ((A.pull f).classify h) = (decode (A.classify h)).pull f :=
    (congrArg decode (A.classify_pull h f)).trans (decode_pull _ _)
  have l : A.compareLift h f ≫ (decode (A.classify h)).projection =
      (decode ((A.pull f).classify h)).projection ≫ f := model.p_lift e
  have r : A.compareLift h f ≫ (decode (A.classify h)).coord =
      (decode ((A.pull f).classify h)).coord := eq_of_heq (Element.mk.inj
        (model.q_lift (A := decode (A.classify h)) (f := f) e)).2
  apply (decode (A.classify h)).square.hom_ext
  · rw [Category.assoc,comparison_coord,lift_coord_assoc,Category.assoc,r,comparison_coord]
    rfl
  · rw [Category.assoc,comparison_projection,lift_projection,Category.assoc,l,
      comparison_projection_assoc]

end Family
end RSTT.Triangulated.Context
