import ModalUniverses.DiagramSections

/-! The hom object of space-valued diagrams and its parametrized comparison
with the object of dependent functions. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
open RSTT.Simplicial.Transfer.Geometric RSTT.Simplicial.Families.Covariant
open RSTT.Simplicial.UniverseExtension Inverse
open RSTT.ModalSTT RSTT.ModalSTT.Directed
open Lock Rules OpenCodes.Geometry
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
namespace Diagrams
variable {C W Z : Double.{u+1}} (a b : Hom C Spaces.{u})

abbrev arrows := Sections.obj Action.endpoints (pair a b)
abbrev transformations := Sections.obj Triangle.Based.endpoints (pair a b)

def components : Hom (arrows a b) (transformations a b) :=
  Sections.map _ Action.comparison Action.endpoints_eq

def glue : Hom (transformations a b) (arrows a b) :=
  Sections.map _ inverse inverse_over

theorem left : Nonempty (Deformation ((glue a b).comp (components a b)) (.id _)) :=
  Modal.Directed.left.elim fun d => ⟨Sections.roundtrip _ _ Action.endpoints_eq _ inverse_over d⟩

theorem right : Nonempty (Deformation ((components a b).comp (glue a b)) (.id _)) :=
  Modal.Directed.right.elim fun d => ⟨Sections.roundtrip _ _ inverse_over _ Action.endpoints_eq d⟩

theorem hom_equivalence : Levelwise (components a b) :=
  Deformation.weak (left a b).some (right a b).some

namespace Presentation
def converted : Field a b ≃ Maps.FunctionOn (embed.comp a) (embed.comp b) where
  toFun k := (inclusionSquare.encode k).pull (Codes.Change.unpack inclusionSquare a)
  invFun k := inclusionSquare.decode (k.pull (Codes.Change.pack inclusionSquare a))
  left_inv k := by
    apply Sec.ext
    refine Eq.trans ?_ (congrArg Sec.map (inclusionSquare.beta k))
    have e := congrArg (inclusionSquare.encode k).map.comp (Codes.Change.unpack_pack inclusionSquare a)
    exact congrArg (fun s : Sec Codes.d (inclusionSquare.name.comp (b.comp (Sec.drop pointed a))) =>
      (inclusionSquare.decode (a:=b.comp (Sec.drop pointed a)) s).map)
        (Sec.ext e)
  right_inv k := by
    apply Sec.ext
    have e := inclusionSquare.eta (a:=b.comp (Sec.drop pointed a))
      (k.pull (Codes.Change.pack inclusionSquare a))
    exact (congrArg (fun z => Hom.comp (Sec.map z) (Codes.Change.unpack inclusionSquare a)) e).trans
      (congrArg k.map.comp (Codes.Change.pack_unpack inclusionSquare a))

def represented (d : Hom C Maps.pairs.{u}) :
    Maps.FunctionOn (Maps.left.comp d) (Maps.right.comp d) ≃ Sec Maps.endpoints d where
  toFun k := Split.transpose (Maps.curryBody d k)
  invFun k := Maps.uncurryBody d (Split.untranspose k)
  left_inv k := congrArg (Maps.uncurryBody d) (Split.beta (Maps.curryBody d k))
  right_inv k := (congrArg Split.transpose (Maps.curry_uncurry d
    (Split.untranspose (p:=Maps.dom) (q:=Maps.cod) k))).trans (Split.eta _)

def paired (d : Hom C (prod Spaces.{u} Spaces.{u})) :
    Sec Maps.endpoints (Action.codes.comp d) ≃ Sec Triangle.Based.endpoints d where
  toFun k := ⟨Sec.extend d k,rfl⟩
  invFun k := ⟨funMap.comp k.map,
    (congrArg (fun z => Hom.comp z k.map) (Sec.var Maps.endpoints Action.codes).lies).trans
      (congrArg Action.codes.comp k.lies)⟩
  left_inv _ := rfl
  right_inv k := Sec.ext (Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at k.lies z).symm rfl))

def fields : Field a b ≃ Sec Triangle.Based.endpoints (pair a b) :=
  (converted a b).trans ((represented (Action.codes.comp (pair a b))).trans (paired (pair a b)))

def dependent (W : Double.{u+1}) :
    Hom W (transformations a b) ≃ Field (a.comp (snd W C)) (b.comp (snd W C)) :=
  let e : Hom W (transformations a b) ≃
      Sections.At Triangle.Based.endpoints (pair a b) W :=
    ⟨Sections.body,Sections.bind,Sections.eta,Sections.beta⟩
  e.trans (fields (a.comp (snd W C)) (b.comp (snd W C))).symm

theorem dependent_pull (s : Hom W (transformations a b)) (t : Hom Z W) :
    dependent a b Z (s.comp t) =
      (dependent a b W s).pull (Split.lift pointed (a.comp (snd W C)) (over t C)) := rfl

end Presentation
end Diagrams
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
