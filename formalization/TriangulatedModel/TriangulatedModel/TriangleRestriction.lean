import TriangulatedModel.TriangleFaces
import TriangulatedModel.FunctionPath

/-! # A dependent triangle and its two initial edges -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace A2.Restriction
variable (X : Cubes.{u})

def origin : X ⟶ second X := zero X ≫ (I (first X)).graph (value (lo _))

@[reassoc] theorem origin_first :
    origin X ≫ (I (first X)).projection = zero X := by
  rw [origin,Category.assoc,Family.graph_projection,Category.comp_id]

theorem side_drop : side X ≫ dropProof X = (I (first X)).graph (value (lo _)) := by
  apply (I (first X)).square.hom_ext
  · change (side X ≫ dropProof X) ≫ right X = _
    rw [side,tuple_drop,point_right,Family.graph_coord]
    rfl
  · rw [Category.assoc,Family.graph_projection]
    exact side_anchor X

theorem zero_side : (zero X ≫ side X) ≫ dropProof X = origin X := by
  rw [Category.assoc,side_drop]; rfl

theorem zero_diag : (zero X ≫ diag X) ≫ dropProof X = origin X := by
  rw [← common,zero_side]

abbrev L := (triangleCondition X).pull (origin X)
abbrev lift := (triangleCondition X).lift (origin X)

@[reassoc] theorem lift_anchor : lift X ≫ anchor X = (L X).projection ≫ zero X := by
  rw [lift,anchor,Family.lift_projection_assoc,origin_first]

def proofAt (w : X ⟶ triples X) (e : w ≫ dropProof X = origin X) : (L X).Value :=
  ⟨w ≫ (triangleCondition X).coord,by
    change (_ ≫ _) ≫ (triangleCondition X).d.p = origin X ≫ (triangleCondition X).name
    rw [Category.assoc,(triangleCondition X).square.w,← Category.assoc]
    exact congrArg (· ≫ (triangleCondition X).name) e⟩

theorem graphAt (w : X ⟶ triples X) (e : w ≫ dropProof X = origin X) :
    (L X).graph (proofAt X w e) ≫ lift X = w := by
  apply (triangleCondition X).square.hom_ext
  · rw [lift,Category.assoc,Family.lift_coord,Family.graph_coord]
    rfl
  · rw [lift,Category.assoc,Family.lift_projection,Family.graph_projection_assoc]
    exact e.symm

abbrev atBottom := proofAt X _ (zero_side X)
abbrev atSelf := proofAt X _ (zero_diag X)

theorem proof_eq : atBottom X = atSelf X := by
  have h : Mono (L X).d.p := id_mono
  exact Subtype.ext ((cancel_mono (L X).d.p).mp ((atBottom X).2.trans (atSelf X).2.symm))

def byEquality {Y : Cubes.{u}} (A : Family Y) (x y : A.Value) (e : x = y) :
    (A.identity x y).Value := by subst y; exact A.refl x

abbrev comparisonPath := byEquality (L X) (atBottom X) (atSelf X) (proof_eq X)

variable {X} (A : Family (first X))

abbrev sectionType := (I X).pi A
abbrev positions (X : Cubes.{u}) := triangleCondition X
abbrev result := A.pull (anchor X)
abbrev triangleType := (I X).pi ((I (first X)).pi ((positions X).pi (result A)))

variable (t : (triangleType A).Value)

def read : (result A).Value :=
  (positions X).body _ ((I (first X)).body _ ((I X).body _ t))

def sideBody : A.Value :=
  ⟨side X ≫ (read A t).val,by
    have h : (read A t).val ≫ A.d.p = anchor X ≫ A.name := (read A t).2
    rw [Category.assoc,h,side_anchor_assoc]⟩

def diagBody : A.Value :=
  ⟨diag X ≫ (read A t).val,by
    have h : (read A t).val ≫ A.d.p = anchor X ≫ A.name := (read A t).2
    rw [Category.assoc,h,diag_anchor_assoc]⟩

def sideSection : (sectionType A).Value := (I X).lam _ (sideBody A t)
def diagSection : (sectionType A).Value := (I X).lam _ (diagBody A t)

abbrev atZero := A.pull (zero X)

def start (f : (sectionType A).Value) : (atZero A).Value :=
  (I X).app A f (value (lo X))

theorem start_side : (start A (sideSection A t)).val =
    zero X ≫ side X ≫ (read A t).val := by
  rw [start,sideSection,Family.app_beta]; rfl

theorem start_diag : (start A (diagSection A t)).val =
    zero X ≫ diag X ≫ (read A t).val := by
  rw [start,diagSection,Family.app_beta]; rfl

def atOrigin : ((atZero A).pull (L X).projection).Value :=
  ⟨lift X ≫ (read A t).val,by
    have h : (read A t).val ≫ A.d.p = anchor X ≫ A.name := (read A t).2
    change (_ ≫ _) ≫ A.d.p = _ ≫ zero X ≫ A.name
    rw [Category.assoc,h,← Category.assoc,lift_anchor,Category.assoc]⟩

theorem start_left : (L X).atArg (atZero A) (atOrigin A t) (atBottom X) =
    start A (sideSection A t) := by
  apply Subtype.ext
  rw [start_side]
  change (L X).graph (atBottom X) ≫ lift X ≫ (read A t).val = _
  rw [← Category.assoc,atBottom,graphAt,Category.assoc]

theorem start_right : (L X).atArg (atZero A) (atOrigin A t) (atSelf X) =
    start A (diagSection A t) := by
  apply Subtype.ext
  rw [start_diag]
  change (L X).graph (atSelf X) ≫ lift X ≫ (read A t).val = _
  rw [← Category.assoc,atSelf,graphAt,Category.assoc]

end A2.Restriction
end RSTT.Triangulated.Context
