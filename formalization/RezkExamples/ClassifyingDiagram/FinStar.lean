import ClassifyingDiagram.Action
import FinTransfer.Bridge

/-!
# The underlying set of a finite pointed set

The object of size 1 represents the entire underlying set including the
basepoint. Restriction of a lift computes the chosen ordinary transport.
-/
namespace RSTT.ClassifyingDiagram
open CategoryTheory Opposite LeanFormalizations.CompleteSegalSpaces
open scoped _root_.Simplicial MonoidalCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
namespace Pointed
open RSTT.Simplicial.Transfer.FinStar

/-- Separate the skeleton from the preorder category on natural numbers. -/
structure Size where
  count : ℕ

instance : SmallCategory Size where
  Hom a b := Based a.count b.count
  id a := .id a.count
  comp f g := f.seq g
  id_comp := Based.left
  comp_id := Based.right
  assoc := Based.assoc

abbrev one : Size := ⟨1⟩
abbrev Elem (s : Size) := V s.count

def identify (s : Size) : (one ⟶ s) ≃ Elem s where
  toFun f := (show Based 1 s.count from f).act 1
  invFun := Based.name
  left_inv := Based.name_read
  right_inv := Based.read_name

theorem finStar_complete : IsCompleteSegalSpaceSpec (diagram Size) := complete Size

/-- The universal family obtained from the HCFP covariant representable. -/
abbrev forget := projection one

theorem forget_left : IsReedyLeftFibration forget := leftFibration one

abbrev G (m n : ℕ) := Apex.Gr (plain Size) m n

def coordinates (m n : ℕ) : LiftCell one m n ≃ Σ D : G m n, Elem (D.obj (0,0)) :=
  (lifts one m n).trans (Equiv.sigmaCongrRight (fun D => identify (D.obj (0,0))))

variable {m n j k : ℕ}

def fiberElements (D : G m n) : Fiber one D ≃ Elem (D.obj (0,0)) :=
  (fiber one D).trans (identify _)

def load (D : G m n) (x : Elem (D.obj (0,0))) : LiftCell one m n :=
  over one D (Based.name x)

theorem coordinates_load (D : G m n) (x : Elem (D.obj (0,0))) :
    coordinates m n (load D x) = ⟨D,x⟩ := by
  exact (coordinates m n).apply_symm_apply ⟨D,x⟩

theorem project_load (D : G m n) (x : Elem (D.obj (0,0))) :
    grids Size m n (project one (load D x)) = D := project_over one D (Based.name x)

abbrev arrow (D : G m n) (p : Fin (m+1) × Fin (n+1)) :
    Based (D.obj (0,0)).count (D.obj p).count := D.map (0,0) p (Fin.zero_le _)

theorem load_change (D : G m n) (x : Elem (D.obj (0,0)))
    (θ : ⦋j⦌ ⟶ ⦋m⦌) (η : ⦋k⦌ ⟶ ⦋n⦌) :
    change one (load D x) θ η =
      load (Apex.pull D (ord θ) (ord η))
        ((arrow D (θ.toOrderHom 0,η.toOrderHom 0)).act x) :=
  (over_natural one D (Based.name x) θ η).trans
    (congrArg (over one (Apex.pull D (ord θ) (ord η)))
      (Based.natural (arrow D (θ.toOrderHom 0,η.toOrderHom 0)) x))

abbrev edge (f : Based j k) : G 1 0 :=
  ModalFin.Cat.Grid.edge (C := plain Size) ⟨j⟩ ⟨k⟩ f

abbrev point (r : ℕ) : G 0 0 := ModalFin.Cat.Grid.constant (C := plain Size) _ ⟨r⟩

abbrev atEnd := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1

/-- The endpoint agrees with the ordinary nerve and §8 chosen transport. -/
theorem endpoint (f : Based j k) (x : V j) :
    change one (load (edge f) x) atEnd (𝟙 ⦋0⦌) = load (point k) (move f x) := by
  rw [load_change, move_eq]
  rfl

theorem endpoint_composite (f : Based j k) (g : Based k m) (x : V j) :
    change one (load (edge (f.seq g)) x) atEnd (𝟙 ⦋0⦌) =
      load (point m) (move g (move f x)) := by
  rw [endpoint,move_seq]

theorem endpoint_identity (x : V j) :
    change one (load (edge (.id j)) x) atEnd (𝟙 ⦋0⦌) = load (point j) x := by
  rw [endpoint,move_id]

theorem permutation_projections (x : V 2) :
    change one (load (edge (swap.seq rho₁)) x) atEnd (𝟙 ⦋0⦌) =
      load (point 1) (move rho₂ x) ∧
    change one (load (edge (swap.seq rho₂)) x) atEnd (𝟙 ⦋0⦌) =
      load (point 1) (move rho₁ x) := by
  rw [swap_first,swap_second]
  exact ⟨endpoint _ _,endpoint _ _⟩

theorem modal_fold (x : V 2) :
    change one (load (edge fold) x) atEnd (𝟙 ⦋0⦌) =
      load (point 1) (((ModalFin.decode.readGrid.app _
        ⟨ModalFin.Examples.foldGrid, ModalFin.Examples.fold_allowed⟩).map
          (0,0) (1,0) (by decide)).val x) := by
  rw [Bridge.fold_transport,endpoint]

end Pointed

end
end RSTT.ClassifyingDiagram
