import OrdinarySlice.Standard

/-!
# Comparison of presentations over the common base

Representability determines a canonical comparison. It preserves the
target and identity strictly, and its geometric image intertwines the two
maps to HCFP's fixed-source arrows.
-/
open CategoryTheory
namespace RSTT.Simplicial.Split.Parameter.OrdinarySlice
open Transfer Double Geometric Families Families.Covariant
open ArrowColumns (Presentation)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 4096

variable {X A B W : Double.{u}} {a : Hom terminal X}
    {f : Hom A X} {g : Hom B X} {i : Hom terminal A} {j : Hom terminal B}
    (P : Presentation a f i) (Q : Presentation a g j)

def mediate : Hom A B := (Q.e A).symm (P.e A (.id _))

theorem correspond (k : Hom W A) :
    Q.e W ((mediate P Q).comp k) = P.e W k := by
  apply Subtype.ext
  rw [Q.natural,mediate,Equiv.apply_symm_apply]
  exact (P.natural (.id _) k).symm

theorem triangle : g.comp (mediate P Q) = f :=
  (Q.target _).symm.trans (by
    rw [mediate,Equiv.apply_symm_apply]
    exact P.target (.id A))

theorem unit : (mediate P Q).comp i = j := by
  apply (Q.e terminal).injective
  rw [correspond]
  exact Subtype.ext (P.unit.trans Q.unit.symm)

theorem retract : (mediate Q P).comp (mediate P Q) = .id _ := by
  apply (P.e A).injective
  rw [correspond,mediate,Equiv.apply_symm_apply]

def change : Double.Equiv A B where
  hom := mediate P Q
  inv := mediate Q P
  left z := Hom.at (retract P Q) z
  right z := Hom.at (retract Q P) z

theorem cells_eq {m n : ℕ} (x : A.level m n) :
    Q.cells m n ((mediate P Q).app x) = P.cells m n x := by
  have h : ArrowColumns.sectionAt ((mediate P Q).app x) =
      (mediate P Q).comp (ArrowColumns.sectionAt x) :=
    Hom.ext fun z => ((mediate P Q).nat z.down.1 z.down.2 x).symm
  apply ArrowColumns.read_injective a m n
  rw [Q.read_cells,P.read_cells,h,correspond]

theorem geometric : Transfer.Reedy.map (mediate P Q) ≫ Q.iso.hom = P.iso.hom := by
  ext m n x
  exact cells_eq P Q (m := m.unop.len) (n := n.unop.len) x

variable {b : Hom Families.one X} (R : Presentation (global b) f i)

def strict : Double.Equiv A (Based.Object b) := change R (standard b)

theorem strict_target : (Based.π b).comp (strict R).hom = f :=
  triangle R (standard b)

theorem strict_unit : (strict R).hom.comp i = mark b :=
  unit R (standard b)

theorem strict_geometric :
    Transfer.Reedy.map (strict R).hom ≫ (standard b).iso.hom = R.iso.hom :=
  geometric R (standard b)

end
end RSTT.Simplicial.Split.Parameter.OrdinarySlice
