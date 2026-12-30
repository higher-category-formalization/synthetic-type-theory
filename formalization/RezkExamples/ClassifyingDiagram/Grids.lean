import ClassifyingDiagram.Basic
import ClassifyingDiagram.Apex
import LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation

/-!
# Reuse the grids of the modal experiment

The comparison keeps all morphisms, including the vertical isomorphisms.
The horizontal faces at zero are the column and tail operations used in
the calculation of covariant representables.
-/
namespace RSTT.ClassifyingDiagram
open CategoryTheory Opposite LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial MonoidalCategory
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable (C : Type u) [SmallCategory C]

def plain : ModalFin.Cat.{u,u} where
  Obj := C
  Hom x y := x ⟶ y
  one x := 𝟙 x
  seq f g := f ≫ g
  left := Category.id_comp
  right := Category.comp_id
  assoc := Category.assoc

abbrev Index (m n : ℕ) := ModalFin.Index ⟨m,n⟩

def asIndex {m n} (p : Box.{u} m n) : Index m n := (p.1.down,p.2.as.down)

def asBox {m n} (p : Index m n) : Box.{u} m n := (⟨p.1⟩,⟨⟨p.2⟩⟩)

def asGrid (m n : ℕ) : Grid C m n ≃ Apex.Gr (plain C) m n where
  toFun D :=
    { obj := fun p => D.obj (asBox p)
      map := fun _ _ t => D.map (homOfLE t,())
      unit := fun _ => D.map_id _
      mul := fun _ _ _ _ _ => (D.map_comp _ _).symm }
  invFun D :=
    { obj := fun p => D.obj (asIndex p)
      map := fun {x y} f => D.map (asIndex x) (asIndex y) (leOfHom f.1 : x.1 ≤ y.1)
      map_id := fun p => D.unit (asIndex p)
      map_comp := fun _ _ => (D.mul _ _ _ _ _).symm }
  left_inv _ := rfl
  right_inv _ := rfl

def grids (m n : ℕ) : Cell C m n ≃ Apex.Gr (plain C) m n :=
  (cells C m n).trans (asGrid C m n)

def vertex (a : C) : Vertex (diagram C) :=
  (grids C 0 0).symm (ModalFin.Cat.Grid.constant _ a)

variable {C} {m n j k : ℕ}

def ord (θ : ⦋j⦌ ⟶ ⦋m⦌) : ModalFin.Ord j m :=
  ⟨θ.toOrderHom,fun h => θ.toOrderHom.monotone h⟩

theorem grids_h (x : Cell C m n) (θ : ⦋j⦌ ⟶ ⦋m⦌) :
    grids C j n (((diagram C).map θ.op).app (op ⦋n⦌) x) =
      (grids C m n x).pull ⟨ord θ,.id n⟩ := by
  change asGrid C j n (cells C j n _) = _
  rw [cells_h]
  rfl

theorem grids_v (x : Cell C m n) (θ : ⦋k⦌ ⟶ ⦋n⦌) :
    grids C m k (((diagram C).obj (op ⦋m⦌)).map θ.op x) =
      (grids C m n x).pull ⟨.id m,ord θ⟩ := by
  change asGrid C m k (cells C m k _) = _
  rw [cells_v]
  rfl

theorem vertex_grid (a : C) (n : ℕ) :
    grids C 0 n (vertexInColumn (diagram C) (vertex C a) (op ⦋n⦌)) =
      ModalFin.Cat.Grid.constant _ a := by
  unfold vertexInColumn
  rw [grids_v, vertex, Equiv.apply_symm_apply]
  rfl

theorem zeroCol (x : Cell C (m+1) n) :
    grids C 0 n (((diagram C).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op).app (op ⦋n⦌) x) =
      (grids C (m+1) n x).pull (ModalFin.Stage.vertex ⟨m+1,n⟩ 0) := by
  rw [grids_h]
  rfl

theorem zeroFace (x : Cell C (m+1) n) :
    grids C m n (((diagram C).map (SimplexCategory.δ (0 : Fin (m+2))).op).app (op ⦋n⦌) x) =
      (grids C (m+1) n x).pull ⟨Apex.skip m,.id n⟩ := by
  rw [grids_h]
  have q : ord (SimplexCategory.δ (0 : Fin (m+2))) = Apex.skip m := by
    apply ModalFin.Ord.ext
    intro i
    change Fin.succAbove 0 i = i.succ
    simp
  rw [q]

end
end RSTT.ClassifyingDiagram
