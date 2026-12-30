import TriangulatedModel.FunctionPath
import TriangulatedModel.SectionStart
import TriangulatedModel.SigmaSplit
import TriangulatedModel.PathContext

/-!
# Pairs of sections with a specified path at a given argument

The path is a third coordinate of a double dependent sum. The unpacking
equations recover the original path including its actual classifying map.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace Boundary
variable {X : Cubes.{u}} (B C : Family X) (m : (C.pull B.projection).Value)

abbrev base := B.again.projection ≫ B.projection
abbrev fiber := C.pull (base B)

def left : (fiber B C).Value :=
  ⟨B.again.projection ≫ m.val,by
    have h : m.val ≫ C.d.p = B.projection ≫ C.name := m.2
    change (_ ≫ _) ≫ C.d.p = (_ ≫ _) ≫ C.name
    rw [Category.assoc,h,Category.assoc]⟩

def right : (fiber B C).Value :=
  ⟨B.lift B.projection ≫ m.val,by
    have h : m.val ≫ C.d.p = B.projection ≫ C.name := m.2
    change (_ ≫ _) ≫ C.d.p = (_ ≫ _) ≫ C.name
    rw [Category.assoc,h,← Category.assoc,B.lift_projection,Category.assoc]⟩

abbrev condition := (fiber B C).identity (left B C m) (right B C m)
abbrev pairs := B.sigma (B.again.sigma (condition B C m))

def encode : (condition B C m).total ≅ (pairs B C m).total :=
  B.again.splitIso (condition B C m) ≪≫ B.splitIso _

@[reassoc] theorem encode_base :
    (encode B C m).hom ≫ (pairs B C m).projection =
      (condition B C m).projection ≫ B.again.projection ≫ B.projection := by
  change (B.again.packMap _ ≫ B.packMap _) ≫ (B.sigma _).projection = _
  rw [Category.assoc,Family.packMap_proj,Family.packMap_proj_assoc]

variable (a b : B.Value)

def coords : X ⟶ B.again.total :=
  B.again.pair (B.graph a)
    ⟨b.val,by
      change _ ≫ B.d.p = B.graph a ≫ B.projection ≫ B.name
      rw [b.2,Family.graph_projection_assoc]⟩

@[reassoc] theorem coords_first :
    coords B a b ≫ B.again.projection = B.graph a := Family.pair_projection _ _ _

@[reassoc] theorem coords_second :
    coords B a b ≫ B.lift B.projection = B.graph b := by
  apply B.square.hom_ext
  · rw [Category.assoc,B.lift_coord,B.graph_coord]
    exact B.again.pair_coord _ _
  · rw [Category.assoc,B.lift_projection,coords_first_assoc,B.graph_projection,B.graph_projection]

theorem boundary_name :
    coords B a b ≫ (condition B C m).name =
      (C.identity (B.atArg C m a) (B.atArg C m b)).name := by
  apply pullback.hom_ext (f := C.d.p) (g := C.d.p)
  · change (_ ≫ pullback.lift _ _ _) ≫ _ = pullback.lift _ _ _ ≫ _
    erw [Category.assoc,pullback.lift_fst,pullback.lift_fst]
    exact coords_first_assoc B a b m.val
  · change (_ ≫ pullback.lift _ _ _) ≫ _ = pullback.lift _ _ _ ≫ _
    erw [Category.assoc,pullback.lift_snd,pullback.lift_snd]
    exact coords_second_assoc B a b m.val

variable (p : (C.identity (B.atArg C m a) (B.atArg C m b)).Value)

def triple : X ⟶ (condition B C m).total :=
  (condition B C m).pair (coords B a b) ⟨p.val,p.2.trans (boundary_name B C m a b).symm⟩

@[reassoc] theorem triple_path : triple B C m a b p ≫ (condition B C m).coord = p.val :=
  Family.pair_coord _ _ _

@[reassoc] theorem triple_proj : triple B C m a b p ≫ (condition B C m).projection =
    coords B a b := Family.pair_projection _ _ _

def pack : (pairs B C m).Value :=
  ⟨triple B C m a b p ≫ (encode B C m).hom ≫ (pairs B C m).coord,by
    rw [Category.assoc,Category.assoc,(pairs B C m).square.w,encode_base_assoc,
      triple_proj_assoc,coords_first_assoc,B.graph_projection_assoc]⟩

theorem unpack :
    (pairs B C m).graph (pack B C m a b p) ≫ (encode B C m).inv = triple B C m a b p := by
  apply (cancel_mono (encode B C m).hom).mp
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  apply (pairs B C m).square.hom_ext
  · rw [Family.graph_coord,Category.assoc]; rfl
  · rw [Family.graph_projection,Category.assoc,encode_base,triple_proj_assoc,coords_first_assoc,
      Family.graph_projection]

end Boundary
end RSTT.Triangulated.Context
