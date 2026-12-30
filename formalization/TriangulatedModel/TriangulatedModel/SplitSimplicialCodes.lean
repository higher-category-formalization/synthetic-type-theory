import TriangulatedModel.SplitSimplicialUniverse

/-!
# Substitution and classification by the split sum

Universe elements are terms of the actual dependent sum. Classification
uses its first projection. Decoding a classified reflection yields the
relative reflected family over the original context.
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
variable {Γ Δ : Cubes.{u+1}}

def named (x : Γ ⟶ ⊤_ _) : Family Γ := ⟨Display.universeType,x⟩
def dependent (x : Γ ⟶ ⊤_ _) := (decode (code (named x).coord)).isSimp
def index (x : Γ ⟶ ⊤_ _) := (named x).encode (dependent x)

theorem name_pull (f : Δ ⟶ Γ) : (type Δ).name = f ≫ (type Γ).name := by
  have e := congrArg (fun t => show Δ ⟶ Display.params (names Γ).d (evidence Γ).d from
    ((names Γ).pull f).encode
    (Family.mk (evidence Γ).d t)) ((names Γ).lift_coord f)
  have h : index (f ≫ terminal.from Γ) = f ≫ (type Γ).name :=
    e.symm.trans ((names Γ).encode_pull (evidence Γ) f)
  rw [terminalIsTerminal.hom_ext (f ≫ terminal.from Γ) (terminal.from Δ)] at h
  exact h

theorem type_pull (f : Δ ⟶ Γ) : type Δ = (type Γ).pull f :=
  congrArg (Family.mk (type Γ).d) (name_pull f)

def change (a : (type Γ).Value) (f : Δ ⟶ Γ) : (type Δ).Value :=
  ⟨f ≫ a.val,by
    change (_ ≫ _) ≫ (type Γ).d.p = _
    rw [Category.assoc,a.2,name_pull f]⟩

theorem point_pull (a : (type Γ).Value) (f : Δ ⟶ Γ) :
    point Δ (change a f) = f ≫ point Γ a := Category.assoc f a.val (result Γ)

def decodeTerm (a : (type Γ).Value) : Family Γ :=
  decode ((names Γ).first (evidence Γ) a)

theorem decode_pull (a : (type Γ).Value) (f : Δ ⟶ Γ) :
    decodeTerm (change a f) = (decodeTerm a).pull f := by
  apply congrArg (Family.mk Display.decoding)
  change ((names Δ).first _ _).val = f ≫ ((names Γ).first _ _).val
  rw [← forget_point,← forget_point,point_pull,Category.assoc]

def proofTerm (a : (type Γ).Value) : (decodeTerm a).isSimp.Value :=
  ⟨point Γ a,forget_point Γ a⟩

theorem classified (p : Δ ⟶ Γ) :
    (∃ (a : (type Γ).Value) (k : Δ ⟶ Universe.Total.{u}),
      IsPullback k p Universe.generic (decodeTerm a).name) ↔
    Universe.IsSmall p ∧ Reflect.Model.fib p := by
  have := Universe.fibration.{u}
  constructor
  · rintro ⟨a,k,s⟩
    exact ⟨((Universe.recognized _).mp ⟨_,_,s⟩).1,
      (Simplicial.Codes.named s).mp ⟨_,forget_point Γ a⟩⟩
  · rintro ⟨m,h⟩
    have := ((Reflect.localized p).mp ((Reflect.Model.fib_iff p).mp h)).1
    obtain ⟨f,k,s⟩ := (Universe.recognized _).mpr ⟨m,this⟩
    obtain ⟨b,e⟩ := (Simplicial.Codes.named s).mpr h
    refine ⟨ofPoint Γ b,k,?_⟩
    change IsPullback k p Universe.generic ((names Γ).first _ _).val
    rw [← forget_point,point_ofPoint,e]
    exact s

def reflectTerm (a : (universeType Γ).Value) : (type Γ).Value :=
  ofPoint Γ (a.val ≫ Simplicial.Codes.reflect)

theorem reflected_pull (a : (universeType Γ).Value) (f : Δ ⟶ Γ) :
    reflectTerm (Context.change a f) = change (reflectTerm a) f := by
  apply point_injective
  rw [point_pull,reflectTerm,reflectTerm,point_ofPoint,point_ofPoint]
  exact Category.assoc _ _ _

theorem decoded_reflection (a : (universeType Γ).Value) :
    IsPullback (Reflect.change (decode a).square ≫ Reflect.Codes.tag ≫ tag ≫
      pullback.snd forget.{u} Universe.generic) (Reflect.family (decode a).projection).hom
      Universe.generic (decodeTerm (reflectTerm a)).name := by
  change IsPullback _ _ _ ((names Γ).first _ _).val
  rw [← forget_point,reflectTerm,point_ofPoint]
  have w := (Simplicial.Codes.decode (decode a).square).paste_horiz
    (IsPullback.of_hasPullback forget.{u} Universe.generic).flip
  rw [Category.assoc,Category.assoc] at w
  exact w

end Context.SimplicialUniverse
end RSTT.Triangulated
