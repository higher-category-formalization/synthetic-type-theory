import ClassifyingDiagram.Grids
import ModalFin.Classifier

/-!
# Classifying diagrams for categories with separate universe levels

Lift objects and arrows to a common universe for the HCFP nerve. The
equivalence with grids and the object restriction both commute with all
simplicial operators. The code family need only be set valued here.
-/
namespace RSTT.ClassifyingDiagram
open CategoryTheory Opposite LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial MonoidalCategory
noncomputable section
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

structure Small (C : ModalFin.Cat.{u,v}) : Type (max u v) where
  val : C.Obj

instance {C : ModalFin.Cat.{u,v}} : SmallCategory (Small C) where
  Hom a b := ULift.{u} (C.Hom a.val b.val)
  id a := ⟨C.one a.val⟩
  comp f g := ⟨C.seq f.down g.down⟩
  id_comp f := congrArg ULift.up (C.left f.down)
  comp_id f := congrArg ULift.up (C.right f.down)
  assoc f g h := congrArg ULift.up (C.assoc f.down g.down h.down)

namespace Small
variable (C : ModalFin.Cat.{u,v})

def lower (m n : ℕ) :
    Apex.Gr (plain (Small C)) m n ≃ C.Grid ⟨m,n⟩ where
  toFun D :=
    { obj := fun p => (D.obj p).val
      map := fun p q t => (D.map p q t).down
      unit := fun p => congrArg ULift.down (D.unit p)
      mul := fun p q r t s => congrArg ULift.down (D.mul p q r t s) }
  invFun D :=
    { obj := fun p => ⟨D.obj p⟩
      map := fun p q t => ⟨D.map p q t⟩
      unit := fun p => congrArg ULift.up (D.unit p)
      mul := fun p q r t s => congrArg ULift.up (D.mul p q r t s) }
  left_inv _ := rfl
  right_inv _ := rfl

def original (m n : ℕ) : Cell (Small C) m n ≃ C.Grid ⟨m,n⟩ :=
  (grids (Small C) m n).trans (lower C m n)

end Small

namespace Cut
variable {C : ModalFin.Cat.{u,v}} (F : ModalFin.Family.{u,v,w} C)

theorem complete_cut : IsCompleteSegalSpaceSpec (diagram (Small F.finStar)) :=
  complete _

def selected (m n : ℕ) :
    Cell (Small F.finStar) m n ≃ F.objectCut.cell ⟨m,n⟩ :=
  (Small.original F.finStar m n).trans
    ⟨F.writeGrid.app _,F.readGrid.app _,fun _ => rfl,fun _ => rfl⟩

theorem natural {m n j k : ℕ} (x : Cell (Small F.finStar) m n)
    (θ : ⦋j⦌ ⟶ ⦋m⦌) (η : ⦋k⦌ ⟶ ⦋n⦌) :
    selected F j k (((diagram (Small F.finStar)).obj (op ⦋j⦌)).map η.op
      (((diagram (Small F.finStar)).map θ.op).app (op ⦋n⦌) x)) =
    F.objectCut.res (ModalFin.Stage.Arr.mk (i := ⟨j,k⟩) (ord θ) (ord η)) (selected F m n x) := by
  unfold selected Small.original
  simp only [Equiv.trans_apply,grids_v,grids_h]
  rfl

end Cut

end
end RSTT.ClassifyingDiagram
