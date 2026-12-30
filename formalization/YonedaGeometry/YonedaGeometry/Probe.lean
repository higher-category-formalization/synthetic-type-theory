import YonedaTransfer

/-! Maps into two dependent products, with arbitrary probes. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

namespace Probe
variable {W V U : Double.{u}} (T : FamilyAt V) (Z : FamilyAt T.total)

abbrev up (g : Hom W V) := Split.lift T.d.p T.name g

def unpack (g : Hom W V) :
    ((T.pi Z).pull g).Value ≃ (Z.pull (up T g)).Value where
  toFun s := applyAt (Z.name.comp (up T g))
    ⟨s.map,s.lies.trans (Split.name_pull Z.name g).symm⟩
  invFun s := ⟨(lam (a := T.name.comp g) s).map,
    (lam s).lies.trans (Split.name_pull Z.name g)⟩
  left_inv s := by
    have h := congrArg Sec.map (piEta (b := Z.name.comp (up T g)) (q := Z.d.p)
      ⟨s.map,s.lies.trans (Split.name_pull Z.name g).symm⟩)
    exact Sec.ext h
  right_inv s := piBeta (a := T.name.comp g) s

theorem natural (g : Hom W V) (s : ((T.pi Z).pull g).Value) (k : Hom U W) :
    unpack T Z (g.comp k) (s.pull k) =
      (unpack T Z g s).pull (up (T.pull g) k) := by
  apply (unpack T Z (g.comp k)).symm.injective
  rw [Equiv.symm_apply_apply]
  refine Sec.ext (Eq.trans ?_ (lam_natural (unpack T Z g s) k).symm)
  have e := (unpack T Z g).symm_apply_apply s
  exact congrArg (fun z => (Sec.map z).comp k) e.symm

variable (R : FamilyAt terminal.{u})

def points (W : Double.{u}) :
    Hom W R.total ≃ (R.pull (Split.forget W)).Value where
  toFun b := ⟨(fresh R.forget).map.comp b,
    ((fresh R.forget).pull b).lies.trans (congrArg R.name.comp (Free.intoTerminal (R.projection.comp b) (Split.forget W)))⟩
  invFun s := Sec.extend (Split.forget W) s
  left_inv b := by
    apply Hom.ext
    intro m n z
    exact Subtype.ext (Prod.ext (Hom.at (Free.intoTerminal (Split.forget W) (R.projection.comp b)) z) rfl)
  right_inv _ := rfl

variable (A : FamilyAt terminal.{u}) (C : FamilyAt A.total) (D : FamilyAt C.total)

abbrev under (W : Double.{u}) := up C (up A (Split.forget W))

def twice (W : Double.{u}) :
    Hom W (A.pi (C.pi D)).total ≃ (D.pull (under A C W)).Value :=
  ((points (A.pi (C.pi D)) W).trans (unpack A (C.pi D) (Split.forget W))).trans
    (unpack C D (up A (Split.forget W)))

def insert (W : Double.{u}) :
    Hom (prod W C.total) (C.pull (up A (Split.forget W))).total :=
  let g := snd W C.total
  let b := Sec.extend (fst W C.total) (p := A.d.p) (a := A.name.comp (Split.forget W))
    ((fresh A.forget).pull (C.projection.comp g))
  Sec.extend b ((fresh C.forget).pull g)

def remove (W : Double.{u}) :
    Hom (C.pull (up A (Split.forget W))).total (prod W C.total) :=
  Families.pair ((A.pull (Split.forget W)).projection.comp
    (C.pull (up A (Split.forget W))).projection) (under A C W)

def sections (W : Double.{u}) :
    Hom W (A.pi (C.pi D)).total ≃ Sec D.d.p (D.name.comp (snd W C.total)) :=
  (twice A C D W).trans {
    toFun := fun s => s.pull (insert A C W)
    invFun := fun s => s.pull (remove A C W)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem sections_pull (b : Hom W (A.pi (C.pi D)).total) (k : Hom U W) :
    sections A C D U (b.comp k) = (sections A C D W b).pull (over k C.total) := by
  have h := natural A (C.pi D) (Split.forget W) (points _ W b) k
  have i := natural C D (up A (Split.forget W))
    (unpack A (C.pi D) (Split.forget W) (points _ W b)) (up (A.pull (Split.forget W)) k)
  rw [← h] at i
  exact Sec.ext (congrArg (fun s => (Sec.map s).comp (insert A C U)) i)

end Probe

end
end RSTT.Simplicial.Split.External
