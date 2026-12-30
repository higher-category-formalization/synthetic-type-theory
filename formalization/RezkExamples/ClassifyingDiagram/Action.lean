import ClassifyingDiagram.Reindex

/-!
# The functorial action on the ordinary fibers

On the initial arrow of a grid, restriction acts by postcomposition with
the map to the new initial corner. The statement concerns the actual
bisimplicial operators of the HCFP left fibration.
-/
namespace RSTT.ClassifyingDiagram
open CategoryTheory Opposite LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial MonoidalCategory
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {m n j k : ℕ}

namespace Apex
variable {C : ModalFin.Cat.{u,u}} {a : C.Obj}

def pad (θ : ModalFin.Ord j m) : ModalFin.Ord (j+1) (m+1) where
  atV := Fin.cases 0 (fun r => (θ.atV r).succ)
  mono := by
    intro i l p
    cases i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      cases l using Fin.cases with
      | zero => exact False.elim (Nat.not_succ_le_zero _ p)
      | succ l => exact Fin.succ_le_succ_iff.mpr (θ.mono (Fin.succ_le_succ_iff.mp p))

def pull (D : Gr C m n) (θ : ModalFin.Ord j m) (η : ModalFin.Ord k n) : Gr C j k :=
  D.pull ⟨θ,η⟩

def next (D : Gr C m n) (f : C.Hom a (D.obj (0,0)))
    (θ : ModalFin.Ord j m) (η : ModalFin.Ord k n) :
    C.Hom a ((pull D θ η).obj (0,0)) :=
  C.seq f (D.map (0,0) (θ.atV 0,η.atV 0) (Fin.zero_le _))

theorem cone_pull (D : Gr C m n) (f : C.Hom a (D.obj (0,0)))
    (θ : ModalFin.Ord j m) (η : ModalFin.Ord k n) :
    (cone D f).pull ⟨pad θ,η⟩ = cone (pull D θ η) (next D f θ η) := by
  apply ModalFin.Cat.Grid.ext
  · rintro ⟨i,r⟩
    change Fin (j+2) at i
    cases i using Fin.cases <;> rfl
  · rintro ⟨i,r⟩ ⟨l,s⟩ p
    change Fin (j+2) at i l
    cases i using Fin.cases <;> cases l using Fin.cases
    · rfl
    · rename_i l
      apply heq_of_eq
      symm
      exact (C.assoc f (D.map (0,0) (θ.atV 0,η.atV 0) (Fin.zero_le _))
        (D.map _ (θ.atV l,η.atV s) (θ.mono (Fin.zero_le l)))).trans
        (congrArg (C.seq f) (D.mul _ _ _ _ _))
    · exact False.elim (Nat.not_succ_le_zero _ p)
    · rfl

end Apex

theorem prolong_ord (θ : ⦋j⦌ ⟶ ⦋m⦌) :
    ord (prolong.{u} θ) = Apex.pad (ord θ) := by
  apply ModalFin.Ord.ext
  intro i
  cases i using Fin.cases with
  | zero => exact prolong_zero θ
  | succ i => exact prolong_succ θ i

variable {C : Type u} [SmallCategory C] (a : C)

abbrev change (s : LiftCell a m n) (θ : ⦋j⦌ ⟶ ⦋m⦌) (η : ⦋k⦌ ⟶ ⦋n⦌) : LiftCell a j k :=
  ((total a).obj (op ⦋j⦌)).map η.op (((total a).map θ.op).app (op ⦋n⦌) s)

theorem over_natural (D : Apex.Gr (plain C) m n) (f : a ⟶ D.obj (0,0))
    (θ : ⦋j⦌ ⟶ ⦋m⦌) (η : ⦋k⦌ ⟶ ⦋n⦌) :
    change a (over a D f) θ η =
      over a (Apex.pull D (ord θ) (ord η))
        (f ≫ D.map (0,0) (θ.toOrderHom 0,η.toOrderHom 0) (Fin.zero_le _)) := by
  apply (cones a j k).injective
  apply Subtype.ext
  unfold change
  rw [cones_v,cones_h,cones_over,cones_over,prolong_ord]
  exact Apex.cone_pull D f (ord θ) (ord η)

end
end RSTT.ClassifyingDiagram
