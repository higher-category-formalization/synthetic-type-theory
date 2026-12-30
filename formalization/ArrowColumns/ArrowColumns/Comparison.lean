import ArrowColumns.Naturality

/-!
# The classifying isomorphism for arbitrary presentations

No Segal or completeness hypothesis is used. The functor of paths on
generalized inputs already determines the fixed-source arrow object.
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

variable {X A : Double.{u}} {a : Hom terminal X} {f : Hom A X} {i : Hom terminal A}

theorem read_identity (a : Hom terminal X) :
    readFiber a (m := 0) (n := 0)
      (vertexMapEquiv _ (constantArrowPoint (obj X) (vertex a))) =
      SSet.const (vertexInColumn (obj X) (vertex a) (op ⦋0⦌)) := by
  rw [constantArrowPoint,Equiv.apply_symm_apply]
  let v := vertexInColumn (obj X) (vertex a) (op ⦋0⦌)
  let Y := fixedSourceArrowsFunctor.obj (pointed v)
  refine Eq.trans (congrArg (fun s : (Δ[0] : SSet.{u}) ⟶ Y =>
      (fixedSourceArrowsHomEquiv (mark a 0) s).val)
    (SSet.yonedaEquiv.symm_apply_apply (constArrow v))) ?_
  exact constArrow_cylinder v

theorem constant_form (a : Hom terminal X) :
    toCylinder ((a.comp (fst terminal Pasting.Line)).comp
      (over (Split.forget (Test 0 0)) Pasting.Line)) =
      SSet.const (vertexInColumn (obj X) (vertex a) (op ⦋0⦌)) := by
  rw [vertexInColumn_zero,vertex_eq]
  apply SSet.hom_ext
  rintro ⟨⟨r⟩⟩
  apply ConcreteCategory.hom_ext
  intro p
  exact a.nat (Transfer.Geometric.constAt (m := r) (d := 0) 0) (Transfer.Arrow.id 0) PUnit.unit

namespace Presentation
variable (P : Presentation a f i) {m n j k : ℕ}

def cells (m n : ℕ) : A.level m n ≃ FiberCell a m n :=
  (represent A m n).trans ((P.e _).trans (toFiber a m n))

theorem read_cells (x : A.level m n) :
    readFiber a (P.cells m n x) = toCylinder (P.e _ (sectionAt x)).val :=
  read_to a (P.e _ (sectionAt x))

theorem cell_h (x : A.level m n) (θ : ⦋j⦌ ⟶ ⦋m⦌) :
    P.cells j n (A.pull (Transfer.Reedy.read θ) (Transfer.Arrow.id n) x) =
      ((arrows (obj X) (vertex a)).map θ.op).app (op ⦋n⦌) (P.cells m n x) := by
  apply read_injective a j n
  rw [read_h,read_cells,read_cells,section_pull,P.natural,cylinder_h]

theorem cell_v (x : A.level m n) (η : ⦋k⦌ ⟶ ⦋n⦌) :
    P.cells m k (A.pull (Transfer.Arrow.id m) (Transfer.Reedy.read η) x) =
      ((arrows (obj X) (vertex a)).obj (op ⦋m⦌)).map η.op (P.cells m n x) := by
  apply read_injective a m k
  rw [read_v,read_cells,read_cells,section_pull,P.natural,cylinder_v]

def level (m : ℕ) : (obj A).obj (op ⦋m⦌) ≅
    (arrows (obj X) (vertex a)).obj (op ⦋m⦌) :=
  NatIso.ofComponents (fun n => (P.cells m n.unop.len).toIso) fun {n k} η => by
    apply ConcreteCategory.hom_ext
    intro x
    exact P.cell_v (m := m) (n := n.unop.len) x η.unop

def iso : obj A ≅ arrows (obj X) (vertex a) :=
  NatIso.ofComponents (fun m => P.level m.unop.len) fun {m j} θ => by
    ext n x
    exact P.cell_h (m := m.unop.len) (n := n.unop.len) x θ.unop

theorem over_base : P.iso.hom ≫ YonedaArrowComparison.target (obj X) (vertex a) =
    Transfer.Reedy.map f := by
  ext m n x
  change (((YonedaArrowComparison.target (obj X) (vertex a)).app m).app n
    (P.cells m.unop.len n.unop.len x)) = f.app (m := m.unop.len) (n := n.unop.len) x
  refine (read_target a (P.cells m.unop.len n.unop.len x)).symm.trans ?_
  rw [read_cells,destination,P.target]
  exact congrArg f.app (A.id x)

theorem identity : point i ≫ P.iso.hom = constantArrowPoint (obj X) (vertex a) := by
  apply (vertexMapEquiv _).injective
  apply read_injective a 0 0
  rw [read_identity,vertexMapEquiv_eq_app _ (point i ≫ _)
    (SSet.yonedaEquiv (𝟙 _))]
  change readFiber a (P.cells 0 0 (i.app PUnit.unit)) = _
  rw [read_cells,section_const,P.natural,P.unit,constant_form]

end Presentation
end
end RSTT.Simplicial.Split.Parameter.ArrowColumns
