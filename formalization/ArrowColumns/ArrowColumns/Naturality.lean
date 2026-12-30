import ArrowColumns.Endpoints

/-!
# The two simplicial actions on fixed-source arrows

Horizontal restriction acts on the test simplex. Vertical restriction
acts on the target of the cylinder through the pointed column functor.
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

variable {X A : Double.{u}} {m n j k : ℕ}

abbrev columnMap (X : Double.{u}) (η : ⦋k⦌ ⟶ ⦋n⦌) : Column X n ⟶ Column X k :=
  (transposeSimplicialSpace (obj X)).map η.op

theorem cylinder_h (z : Paths X m n) (θ : ⦋j⦌ ⟶ ⦋m⦌) :
    toCylinder (z.comp (over (postBox (Transfer.Reedy.read θ) (Transfer.Arrow.id n)) Pasting.Line)) =
      ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map θ) ≫ toCylinder z := by
  apply SSet.hom_ext
  rintro ⟨⟨r⟩⟩
  apply ConcreteCategory.hom_ext
  intro p
  rfl

theorem cylinder_v (z : Paths X m n) (η : ⦋k⦌ ⟶ ⦋n⦌) :
    toCylinder (z.comp (over (postBox (Transfer.Arrow.id m) (Transfer.Reedy.read η)) Pasting.Line)) =
      toCylinder z ≫ columnMap X η := by
  apply SSet.hom_ext
  rintro ⟨⟨r⟩⟩
  apply ConcreteCategory.hom_ext
  intro p
  let t := (Simplex.iso 1).toMap.app (Transfer.Reedy.decode p.1)
  refine Eq.trans ?_ (z.nat (Transfer.Arrow.id r) (Transfer.Reedy.read η)
    (⟨(Transfer.Reedy.decode p.2,Transfer.Arrow.id n)⟩,t))
  apply congrArg z.app
  exact Prod.ext rfl (Pasting.Line.id (n := n) t).symm

theorem read_h (a : Hom terminal X) (z : FiberCell a m n) (θ : ⦋j⦌ ⟶ ⦋m⦌) :
    readFiber a (((arrows (obj X) (vertex a)).map θ.op).app (op ⦋n⦌) z) =
      ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map θ) ≫ readFiber a z := by
  change (fixedSourceArrowsHomEquiv (mark a n)
    (SSet.yonedaEquiv.symm ((fixedSourceArrows (mark a n)).map θ.op z))).val = _
  rw [← SSet.yonedaEquiv_symm_naturality_left, fixedSourceArrowsHomEquiv_naturality]
  rfl

theorem read_v (a : Hom terminal X) (z : FiberCell a m n) (η : ⦋k⦌ ⟶ ⦋n⦌) :
    readFiber a (((arrows (obj X) (vertex a)).obj (op ⦋m⦌)).map η.op z) =
      readFiber a z ≫ columnMap X η := by
  let g := (pointedColumns (obj X) (vertex a)).map η.op
  change (fixedSourceArrowsHomEquiv (mark a k)
    (SSet.yonedaEquiv.symm ((fixedSourceArrowsMap g).app (op ⦋m⦌) z))).val = _
  refine Eq.trans (congrArg (fun s : (Δ[m] : SSet.{u}) ⟶ fixedSourceArrows (mark a k) =>
    (fixedSourceArrowsHomEquiv (mark a k) s).val)
    (SSet.yonedaEquiv_symm_comp (n := ⦋m⦌) z (fixedSourceArrowsMap g)).symm) ?_
  exact fixedSourceArrowsMap_onCylinder g (SSet.yonedaEquiv.symm z)

theorem read_target (a : Hom terminal X) (z : FiberCell a m n) :
    SSet.yonedaEquiv (leftCylinderEndpoint 1 Δ[m] ≫ readFiber a z) =
      (((target (obj X) (vertex a)).app (op ⦋m⦌)).app (op ⦋n⦌) z) := by
  unfold readFiber
  rw [fixedSourceArrowsHomEquiv_target,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply]
  rfl

end
end RSTT.Simplicial.Split.Parameter.ArrowColumns
