import ArrowColumns.Cylinder

/-!
# Fixed-source cylinders

The source equation on the rectangular test is exactly the source
equation in HCFP's cylinder model. Yoneda identifies the target of the
cylinder with the syntactic endpoint at the test identity.
-/
open CategoryTheory Opposite
open scoped Simplicial MonoidalCategory
open LeanFormalizations.CompleteSegalSpaces
open LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison
open LeanFormalizations.Quasicategories

namespace RSTT.Simplicial.Split.Parameter.ArrowColumns
open Transfer Double Families Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 4096

variable {X A : Double.{u}} {m n : ℕ}

abbrev mark (a : Hom terminal X) (n : ℕ) : (Column X n) _⦋0⦌ :=
  SSet.yonedaEquiv (((pointedColumns (obj X) (vertex a)).obj (op ⦋n⦌)).hom)

theorem mark_eq (a : Hom terminal X) (n : ℕ) :
    mark a n = vertexInColumn (obj X) (vertex a) (op ⦋n⦌) :=
  SSet.yonedaEquiv_const _

theorem vertex_eq (a : Hom terminal X) :
    vertex a = a.app (m := 0) (n := 0) PUnit.unit := by
  exact vertexMapEquiv_eq_app _ (point a) (SSet.yonedaEquiv (𝟙 _))

theorem mark_value (a : Hom terminal X) (n : ℕ) :
    mark a n = a.app (m := 0) (n := n) PUnit.unit := by
  rw [mark_eq,vertexInColumn,vertex_eq]
  exact (a.nat (Transfer.Arrow.id 0)
    (Transfer.Reedy.read (SimplexCategory.isTerminalZero.from ⦋n⦌)) PUnit.unit).symm

theorem source (z : Paths X m n) :
    SSet.yonedaEquiv (leftCylinderEndpoint 0 Δ[m] ≫ toCylinder z) =
      (Pasting.src z).app ⟨top m n⟩ := by
  change z.app (⟨top m n⟩,(Simplex.iso 1).toMap.app (Geometric.constAt (m := m) 0)) = _
  exact congrArg (fun t => z.app (⟨top m n⟩,t)) (start m n)

theorem destination (z : Paths X m n) :
    SSet.yonedaEquiv (leftCylinderEndpoint 1 Δ[m] ≫ toCylinder z) =
      (Pasting.tgt z).app ⟨top m n⟩ := by
  change z.app (⟨top m n⟩,(Simplex.iso 1).toMap.app (Geometric.constAt (m := m) 1)) = _
  exact congrArg (fun t => z.app (⟨top m n⟩,t)) (finish m n)

theorem fixed_iff (a : Hom terminal X) (z : Paths X m n) :
    Pasting.src z = a.comp (Split.forget (Test m n)) ↔
      leftCylinderEndpoint 0 Δ[m] ≫ toCylinder z = SSet.const (mark a n) := by
  rw [← (represent X m n).symm.injective.eq_iff,← SSet.yonedaEquiv.injective.eq_iff,
    source,mark_value]
  have p : SSet.yonedaEquiv (SSet.const (X := (Δ[m] : SSet.{u}))
      (Y := Column X n) (a.app (m := 0) (n := n) PUnit.unit)) = a.app (m := m) (n := n) PUnit.unit :=
    (a.nat (Transfer.Geometric.constAt (m := m) (d := 0) 0) (Transfer.Arrow.id n) PUnit.unit).symm
  rw [p]
  rfl

abbrev FiberCell (a : Hom terminal X) (m n : ℕ) :=
  ((arrows (obj X) (vertex a)).obj (op ⦋m⦌)).obj (op ⦋n⦌)

def baseCylinder (a : Hom terminal X) (m n : ℕ) :
    Based a (Test m n) ≃
      {c : Cylinder X m n // leftCylinderEndpoint 0 Δ[m] ≫ c = SSet.const (mark a n)} :=
  Equiv.subtypeEquiv (cylinder X m n) (fixed_iff a)

def toFiber (a : Hom terminal X) (m n : ℕ) : Based a (Test m n) ≃ FiberCell a m n :=
  (baseCylinder a m n).trans
    ((fixedSourceArrowsHomEquiv (mark a n)).symm.trans SSet.yonedaEquiv)

def readFiber (a : Hom terminal X) {m n : ℕ} (z : FiberCell a m n) : Cylinder X m n :=
  (fixedSourceArrowsHomEquiv (mark a n)
    ((SSet.yonedaEquiv (X := fixedSourceArrows (mark a n)) (n := ⦋m⦌)).symm z)).val

theorem read_injective (a : Hom terminal X) (m n : ℕ) :
    Function.Injective (readFiber a (m := m) (n := n)) := by
  intro x y p
  apply (SSet.yonedaEquiv (X := fixedSourceArrows (mark a n)) (n := ⦋m⦌)).symm.injective
  apply (fixedSourceArrowsHomEquiv (mark a n)).injective
  exact Subtype.ext p

theorem read_to (a : Hom terminal X) (z : Based a (Test m n)) :
    readFiber a (toFiber a m n z) = toCylinder z.val := by
  let d := (fixedSourceArrowsHomEquiv (T := (Δ[m] : SSet.{u})) (mark a n)).symm.trans
    SSet.yonedaEquiv
  exact congrArg Subtype.val (d.symm_apply_apply (baseCylinder a m n z))

end
end RSTT.Simplicial.Split.Parameter.ArrowColumns
