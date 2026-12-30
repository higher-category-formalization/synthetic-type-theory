import ReedyModel.Parameter.Objects
import Reedy.Left

/-!
# Comparing a Σ context with a two-step extension

Both projection equations hold on cells of the original split presentation.
The trivial fibration comparison is valid over any isomorphic parameter object.
-/
namespace RSTT.Simplicial.Split.Parameter
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
universe u
noncomputable section
namespace Telescope
variable {X : Double.{u}} (A : TypeOver X) (C : TypeOver A.total)

def collapse : Hom C.total (TypeOver.sigma A C).total :=
  let z := (toGeneric C.name).comp C.projection
  let e : Sec C.d.p ((ev A.d.p C.d.V).comp z) :=
    ⟨(fresh C).map, (fresh C).lies.trans
      (congrArg (fun g => Hom.comp g C.projection) (compute C.name).symm)⟩
  Sec.extend (A.projection.comp C.projection)
    (p := (TypeOver.sigma A C).d.p) (a := (TypeOver.sigma A C).name)
    ⟨Sec.extend z e,rfl⟩

def firstPoint : Hom (TypeOver.sigma A C).total A.total :=
  let S := TypeOver.sigma A C
  Sec.extend S.projection (p := A.d.p) (a := A.name)
    ⟨(Sec.var A.d.p (proj A.d.p C.d.V)).map.comp
      ((inner A.d.p C.d.p).comp (fresh S).map),by
      apply Hom.ext
      intro m n z
      exact z.val.2.val.1.property.trans (congrArg (proj A.d.p C.d.V).app z.property)⟩

def expand : Hom (TypeOver.sigma A C).total C.total :=
  Sec.extend (firstPoint A C) (p := C.d.p) (a := C.name)
    ⟨(Sec.var C.d.p (ev A.d.p C.d.V)).map.comp (fresh (TypeOver.sigma A C)).map,by
      apply Hom.ext
      intro m n z
      have h : z.val.2.val.1 = (toGeneric C.name).app ((firstPoint A C).app z) :=
        Subtype.ext (Prod.ext z.property rfl)
      exact z.val.2.property.trans ((congrArg (ev A.d.p C.d.V).app h).trans
        (Hom.at (compute C.name) _))⟩

def associated : Double.Equiv (TypeOver.sigma A C).total C.total where
  hom := expand A C
  inv := collapse A C
  left z := Subtype.ext (Prod.ext rfl
    (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext z.property.symm rfl)) rfl)))
  right _ := rfl

def identity (X : Double.{u}) : Double.Equiv X X := ⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩

def opposite {W X : Double.{u}} (e : Double.Equiv X W) : Double.Equiv W X :=
  ⟨e.inv,e.hom,e.right,e.left⟩

variable {B E W : Double.{u}}

def baseComparison (p : Hom E B) (e : Double.Equiv W B) : Comparison (Sec.drop p e.hom) p where
  source := {
    hom := (Sec.var p e.hom).map
    inv := Sec.extend (e.inv.comp p) ⟨.id _,Hom.ext fun _ => (e.right _).symm⟩
    left z := Subtype.ext (Prod.ext ((congrArg e.inv.app z.property).trans (e.left _)) rfl)
    right _ := rfl }
  target := e
  comm z := z.property.symm

theorem trivial (p : Hom E B) (e : Double.Equiv W B) :
    Triv (Sec.drop p e.hom) ↔ Triv p :=
  (rectangleTest _).symm.trans ((baseComparison p e).test.trans (rectangleTest _))

theorem contractible (A : TypeOver W) :
    Nonempty (contract A).Value ↔ Triv A.projection :=
  Paths.contraction_iff _ A.name A.d.ok (paths_valid A.d)

theorem forallAt (A : TypeOver W) (P : TypeOver A.total) :
    Nonempty (TypeOver.pi A P).Value ↔ Nonempty P.Value :=
  ⟨fun ⟨v⟩ => ⟨applyAt P.name v⟩,fun ⟨b⟩ => ⟨lam b⟩⟩

end Telescope
end
end RSTT.Simplicial.Split.Parameter
