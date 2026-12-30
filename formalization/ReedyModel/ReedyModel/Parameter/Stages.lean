import ReedyModel.Parameter.Telescope

/-!
# Arbitrary stages of a closed telescope

After pullback to W, each of the extended contexts is a product with W.
This compares the contraction test with triviality of a product of maps.
It does not require W to be fibrant or to have a global point.
-/
namespace RSTT.Simplicial.Split.Parameter.Stages
open Transfer Double Families Transfer.Reedy
universe u
noncomputable section
variable {W V X Y Z : Double.{u}} (e : Double.Equiv V (prod W X)) (A : TypeOver X)

def root (g : Hom W terminal.{u}) : Double.Equiv W (prod W terminal.{u}) where
  hom := pair (.id _) g
  inv := fst _ _
  left _ := rfl
  right _ := Prod.ext rfl (Subsingleton.elim (α := PUnit.{u+1}) _ _)

def point := (snd W X).comp e.hom

def extend : Double.Equiv (A.pull (point e)).total (prod W A.total) where
  hom := pair (((fst W X).comp e.hom).comp (A.pull (point e)).projection)
    (lift A.d.p A.name (point e))
  inv := Sec.extend (e.inv.comp (tensor (.id _) A.projection))
    (p := A.d.p) (a := (A.name.comp (point e)))
    ⟨(fresh A).map.comp (snd W A.total),by
      apply Hom.ext
      intro m n z
      refine z.2.property.trans (congrArg A.name.app ?_)
      exact congrArg Prod.snd (e.right (z.1,z.2.val.1)).symm⟩
  left z := Subtype.ext (Prod.ext (e.left _) rfl)
  right z := by
    have p := e.right (z.1,z.2.val.1)
    have t := congrArg Prod.fst p
    have u := congrArg Prod.snd p
    exact Prod.ext t (Subtype.ext (Prod.ext u rfl))

def reads (A : TypeOver X) : Prop := Nonempty (A.pull (point e)).Value

theorem quantify (P : TypeOver A.total) :
    reads e (TypeOver.pi A P) ↔ reads (extend e A) P := by
  unfold reads
  rw [← TypeOver.pi_pull]
  exact Telescope.forallAt _ _

def square : Comparison (A.pull (point e)).projection (tensor (.id W) A.projection) :=
  ⟨extend e A,e,fun _ => rfl⟩

theorem contraction :
    reads e (contract A) ↔ Triv (tensor (.id W) A.projection) := by
  unfold reads
  rw [contract_eq,← TypeOver.contractible_pull]
  exact (Telescope.contractible _).trans
    ((rectangleTest _).symm.trans ((square e A).test.trans (rectangleTest _)))

def product (W : Double.{u}) {X Y : Double.{u}} (a : Double.Equiv X Y) :
    Double.Equiv (prod W X) (prod W Y) where
  hom := tensor (.id _) a.hom
  inv := tensor (.id _) a.inv
  left z := Prod.ext rfl (a.left z.2)
  right z := Prod.ext rfl (a.right z.2)

def compare (W : Double.{u}) {S : Double.{u}} {p : Hom X Y} {q : Hom Z S}
    (c : Comparison p q) :
    Comparison (tensor (.id W) p) (tensor (.id W) q) :=
  ⟨product W c.source,product W c.target,fun z => Prod.ext rfl (c.comm z.2)⟩

end
end RSTT.Simplicial.Split.Parameter.Stages
