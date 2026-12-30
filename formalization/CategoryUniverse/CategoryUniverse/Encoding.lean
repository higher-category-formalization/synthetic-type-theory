import CategoryUniverse.Syntax
import CategoryUniverse.Intrinsic

/-! A small presentation of the entire category universe and its
family as two *terms* of the pre-existing, next Tarski universe. -/
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.CategoryUniverse
open Simplicial.Transfer Simplicial.Transfer.Double Simplicial.Transfer.Reedy
open Simplicial.Split Simplicial.Families Simplicial.DirectedUniverse.Modal.Resolved
open World World.Categories Simplicial.DirectedUniverse.Modal.OpenCodes.Geometry
open RSTT.RezkComparison RSTT.Simplicial.Split.Classified
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option maxRecDepth 5100
open Simplicial.Families.Universe Simplicial.UniverseExtension
namespace Encoding
variable {E X : Double.{u}} (p : Hom E X)

def represent (h : Fib p) : Classification p Codes.d.{u} :=
  horns.classify (direct p) ((horns_iff _).mpr ((hornTest _).mpr h))

def categories := represent (terminalMap codes.{u}) (terminalFib _)
def elements := represent Elements.project.{u} Elements.relative.reedy

def name : Codes.Code unitObject.{u+2} :=
  categories.{u}.name.comp ⟨fun _ => ⟨()⟩,fun _ _ _ => rfl⟩

abbrev space : Fam empty.{u+2} := Codes.el name.{u}
abbrev context := empty.extend space.{u}

def point : Hom context.{u}.obj codes.{u} :=
  (categories.decode (a:=⟨fun _ => ⟨()⟩,fun _ _ _ => rfl⟩) (World.top (G:=empty) space)).map

def family : Codes.Code context.{u}.obj := elements.name.comp point

variable {T : Double.{u+2}}

def encode (a : Hom T codes.{u}) : Sec Codes.d (name.comp (terminalMap T)) :=
  categories.encode (a:=⟨fun _ => ⟨()⟩,fun _ _ _ => rfl⟩) ⟨a,rfl⟩

def decode (a : Sec Codes.d.{u+1} (name.comp (terminalMap T))) : Hom T codes.{u} :=
  (categories.decode (a:=⟨fun _ => ⟨()⟩,fun _ _ _ => rfl⟩) a).map

def parameters (T : Double.{u+2}) :
    Hom T codes.{u} ≃ Sec Codes.d (name.comp (terminalMap T)) where
  toFun := encode
  invFun := decode
  left_inv a := congrArg Sec.map
    (categories.beta (a:=⟨fun _ => ⟨()⟩,fun _ _ _ => rfl⟩) ⟨a,rfl⟩)
  right_inv a := categories.eta (a:=⟨fun _ => ⟨()⟩,fun _ _ _ => rfl⟩) a

def substitute (a : Hom T codes.{u}) : Hom T context.{u}.obj :=
  Sec.extend (terminalMap T) (encode a)

theorem beta (a : Hom T codes.{u}) :
    family.comp (substitute a) = elements.name.comp a :=
  congrArg elements.name.comp ((parameters T).symm_apply_apply a)

/-- A code in the ordinary universe decodes to precisely the sections
of the previously constructed universal family. -/
def sections (a : Hom T codes.{u}) :
    Sec Elements.project a ≃ (Codes.el (family.comp (substitute a))).Value := by
  rw [beta]
  exact ⟨elements.encode,elements.decode,elements.beta,elements.eta⟩

theorem change {W : Double.{u+2}} (a : Hom T codes.{u}) (k : Hom W T) :
    substitute (a.comp k) = (substitute a).comp k := rfl

theorem action {W : Double.{u+2}} {a : Hom T codes.{u}} (s : Sec Elements.project a) (k : Hom W T) :
    elements.encode (s.pull k) = (elements.encode s).pull k := elements.encode_pull s k

end Encoding
end
end RSTT.CategoryUniverse
