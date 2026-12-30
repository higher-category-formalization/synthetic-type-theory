import ClassifyingDiagram.Action
import ModalFin.Points

/-!
# The category of elements of a representable family

The comparison is made over a fixed ordinary category. In every
bidegree the additional data of a diagram of elements consist of a
compatible section of the base diagram. This section is determined
by the value at the initial corner.
-/
namespace RSTT.ClassifyingDiagram
open CategoryTheory Opposite LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial MonoidalCategory
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {C Y : Type u} [SmallCategory C] [SmallCategory Y] {m n j k : ℕ}

abbrev onFunctor (U : C ⥤ Y) : diagram C ⟶ diagram Y :=
  coherentNerve.map (nerveMap U)

theorem cells_map (U : C ⥤ Y) (x : Cell C m n) :
    cells Y m n (((onFunctor U).app (op ⦋m⦌)).app (op ⦋n⦌) x) =
      cells C m n x ⋙ U := by
  apply (nerveEquivalence Y m n).injective
  change nerveMap (cells Y m n (((onFunctor U).app (op ⦋m⦌)).app (op ⦋n⦌) x)) =
    nerveMap (cells C m n x) ≫ nerveMap U
  rw [nerve_cells,nerve_cells,Category.assoc]
  exact congrArg (fun z => (weight.{u} m n).hom ≫ z)
    (coherentNerveSimplexEquiv_map (nerveMap U) ⦋m⦌ ⦋n⦌ x)

abbrev SetFamily (C : Type u) [SmallCategory C] := ModalFin.Family.{u,u,u} (plain C)

def Elements (F : SetFamily C) := F.pointing

instance (F : SetFamily C) : SmallCategory (Elements F) where
  Hom := F.pointed.Hom
  id := F.pointed.one
  comp := F.pointed.seq
  id_comp := F.pointed.left
  comp_id := F.pointed.right
  assoc := F.pointed.assoc

def drop (F : SetFamily C) : Elements F ⥤ C where
  obj x := (show F.pointing from x).1
  map f := Subtype.val f

/-- Representability of F by a, in ordinary sets. -/
structure Names (a : C) (F : SetFamily C) where
  identify : ∀ c : C, (a ⟶ c) ≃ F.el c
  natural : ∀ {b c : C} (f : a ⟶ b) (g : b ⟶ c), identify c (f ≫ g) = F.act g (identify b f)

namespace Names
variable {a : C} {F : SetFamily C} (R : Names a F)

def value (D : Apex.Gr (plain C) m n) : F.el (D.obj (0,0)) ≃ F.Points D where
  toFun := ModalFin.Family.Points.fromStart
  invFun p := p.value (0,0)
  left_inv := ModalFin.Family.Points.fromStart_value
  right_inv p := ModalFin.Family.Points.ext fun b => p.along (0,0) b (Fin.zero_le _)

def decorate (D : Apex.Gr (plain C) m n) (f : a ⟶ D.obj (0,0)) :
    Apex.Gr (plain (Elements F)) m n :=
  (value (F := F) D (R.identify _ f)).total

def decorated (m n : ℕ) :
    (Σ D : Apex.Gr (plain C) m n, (a ⟶ D.obj (0,0))) ≃
      Apex.Gr (plain (Elements F)) m n :=
  let z := F.pointsIso ⟨m,n⟩
  (Equiv.sigmaCongrRight fun D => (R.identify (D.obj (0,0))).trans (value D)).trans
    ⟨z.invFun,z.toFun,z.right,z.left⟩

def compareCells (m n : ℕ) : LiftCell a m n ≃ Cell (Elements F) m n :=
  (lifts a m n).trans ((R.decorated m n).trans (grids (Elements F) m n).symm)

theorem compare_over (D : Apex.Gr (plain C) m n) (f : a ⟶ D.obj (0,0)) :
    grids (Elements F) m n (R.compareCells m n (over a D f)) = R.decorate D f := by
  simp only [compareCells,over,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem drop_cells (s : Cell (Elements F) m n) :
    grids C m n (((onFunctor (drop F)).app (op ⦋m⦌)).app (op ⦋n⦌) s) =
      F.forgetPoints (grids (Elements F) m n s) := by
  unfold grids
  rw [Equiv.trans_apply,cells_map]
  rfl

theorem compare_drop (s : LiftCell a m n) :
    ((onFunctor (drop F)).app (op ⦋m⦌)).app (op ⦋n⦌) (R.compareCells m n s) = project a s := by
  obtain ⟨⟨D,f⟩,rfl⟩ := (lifts a m n).symm.surjective s
  apply (grids C m n).injective
  change grids C m n (((onFunctor (drop F)).app _).app _ (R.compareCells m n (over a D f))) =
    grids C m n (project a (over a D f))
  rw [drop_cells,compare_over,project_over]
  rfl

theorem decorate_pull (D : Apex.Gr (plain C) m n) (f : a ⟶ D.obj (0,0))
    (θ : ModalFin.Ord j m) (η : ModalFin.Ord k n) :
    (R.decorate D f).pull (ModalFin.Stage.Arr.mk (i := ⟨j,k⟩) θ η) =
      R.decorate (Apex.pull D θ η) (Apex.next D f θ η) := by
  change ((ModalFin.Family.Points.fromStart (D := D) (F := F) (R.identify _ f)).pull
    (ModalFin.Stage.Arr.mk (i := ⟨j,k⟩) θ η)).total =
    (ModalFin.Family.Points.fromStart (D := Apex.pull D θ η) (F := F)
      (R.identify _ (f ≫ D.map (0,0) (θ.atV 0,η.atV 0) (Fin.zero_le _)))).total
  rw [ModalFin.Family.Points.fromStart_pull,R.natural]
  rfl

theorem compare_change (s : LiftCell a m n) (θ : ⦋j⦌ ⟶ ⦋m⦌) (η : ⦋k⦌ ⟶ ⦋n⦌) :
    R.compareCells j k (change a s θ η) =
      ((diagram (Elements F)).obj (op ⦋j⦌)).map η.op
        (((diagram (Elements F)).map θ.op).app (op ⦋n⦌) (R.compareCells m n s)) := by
  obtain ⟨⟨D,f⟩,rfl⟩ := (lifts a m n).symm.surjective s
  apply (grids (Elements F) j k).injective
  have e : (lifts a m n).symm ⟨D,f⟩ = over a D f := rfl
  rw [e,over_natural,grids_v,grids_h,compare_over,compare_over]
  exact (R.decorate_pull D f (ord θ) (ord η)).symm

end Names

end
end RSTT.ClassifyingDiagram
