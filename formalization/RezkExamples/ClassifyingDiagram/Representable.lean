import ClassifyingDiagram.Grids

/-!
# The ordinary representable as a Reedy left fibration

The HCFP projection uses joins. Its actual simplices are compared with
grids carrying a single map from the representing object. Deleting the
first column computes the projection in every bidegree.
-/
namespace RSTT.ClassifyingDiagram
open CategoryTheory Opposite LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial MonoidalCategory
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {C : Type u} [SmallCategory C] (a : C) (m n : ℕ)

abbrev total : BisimplicialSet.{u} := covariantRepresentable (diagram C) (vertex C a)

abbrev projection : total a ⟶ diagram C := covariantRepresentableProjection (diagram C) (vertex C a)

theorem leftFibration : IsReedyLeftFibration (projection a) :=
  isReedyLeftFibration_covariantRepresentableProjection (complete C).1 (vertex C a)

abbrev LiftCell := ((total a).obj (op ⦋m⦌)).obj (op ⦋n⦌)

def cones : LiftCell a m n ≃ Apex.based (plain C) a m n :=
  (covariantRepresentableObjEquiv (diagram C) (vertex C a) m (op ⦋n⦌)).trans <|
    Equiv.subtypeEquiv (grids C (m+1) n) (by
      intro x
      change _ ↔ (grids C (m+1) n x).pull (ModalFin.Stage.vertex ⟨m+1,n⟩ 0) =
        ModalFin.Cat.Grid.constant _ a
      rw [← zeroCol,← vertex_grid]
      exact (grids C 0 n).injective.eq_iff.symm)

def lifts : LiftCell a m n ≃ Σ D : Apex.Gr (plain C) m n, (a ⟶ D.obj (0,0)) :=
  let q := Apex.decompose (plain C) a m n
  (cones a m n).trans ⟨q.toFun,q.invFun,q.left,q.right⟩

variable {m n}

abbrev project (s : LiftCell a m n) := ((projection a).app (op ⦋m⦌)).app (op ⦋n⦌) s

theorem project_grid (s : LiftCell a m n) :
    grids C m n (project a s) = (lifts a m n s).1 := by
  unfold project projection
  rw [covariantRepresentableProjection_objEquiv,zeroFace]
  rfl

def fixed {X : Type*} {F : X → Type*} (x : X) :
    {z : Sigma F // z.1 = x} ≃ F x where
  toFun z := cast (congrArg F z.property) z.val.2
  invFun y := ⟨⟨x,y⟩,rfl⟩
  left_inv := by rintro ⟨⟨z,w⟩,e⟩; change z = x at e; subst z; rfl
  right_inv _ := rfl

abbrev Fiber (D : Apex.Gr (plain C) m n) :=
  {s : LiftCell a m n // grids C m n (project a s) = D}

def fiber (D : Apex.Gr (plain C) m n) : Fiber a D ≃ (a ⟶ D.obj (0,0)) :=
  (Equiv.subtypeEquiv (lifts a m n) (p := fun s => grids C m n (project a s) = D)
    (q := fun z => z.1 = D) fun s => by rw [project_grid]).trans (fixed D)

/-- The section selected by an arrow has the original grid as projection. -/
def over (D : Apex.Gr (plain C) m n) (f : a ⟶ D.obj (0,0)) : LiftCell a m n :=
  (lifts a m n).symm ⟨D,f⟩

theorem project_over (D : Apex.Gr (plain C) m n) (f : a ⟶ D.obj (0,0)) :
    grids C m n (project a (over a D f)) = D := by
  rw [project_grid,over,Equiv.apply_symm_apply]

theorem cones_over (D : Apex.Gr (plain C) m n) (f : a ⟶ D.obj (0,0)) :
    cones a m n (over a D f) = Apex.attach D f := by
  change cones a m n ((cones a m n).symm (Apex.attach D f)) = _
  rw [Equiv.apply_symm_apply]

end
end RSTT.ClassifyingDiagram
