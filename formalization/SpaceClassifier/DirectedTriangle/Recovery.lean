import DirectedTriangle.Motion

/-! The two sweeps recover a family on either shape from its transport data. -/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Triangle
open Transfer Transfer.Double Families Families.Universe
open Transfer.Reedy hiding decode
open Split hiding proj
open UniverseExtension Families.Covariant Transfer.Geometric Inverse
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096


variable (s : Bool)

def east : Hom (E.{u} s) Sweep.E where
  app z := ⟨(((secondLeg s).app z.val.1.1,z.val.1.2.u),raw.app ((carry s).app z)),
    ((carry s).app z).property.trans (congrArg tests.inclusion.app (Hom.at (carry_over s) z))⟩
  nat i j z := Subtype.ext (Prod.ext (Prod.ext ((secondLeg s).nat i j z.val.1.1) rfl)
    ((raw.comp (carry s)).nat i j z))

abbrev back := Sweep.tick.comp (east.{u} s)
def front : Hom (E.{u} s) intervalObject :=
  ⟨fun z => z.val.1.2.t,fun _ _ _ => rfl⟩
abbrev innerTime := (front s).comp (incl (back.{u} s))

def toA : Hom (cut (innerTime.{u} s)) (A s) where
  app z := ⟨(z.val.val.val.1.1,z.val.val.val.2),
    z.val.val.property.trans (congrArg (tests.inclusion.comp (T s)).app
      (show z.val.val.val.1 = (z.val.val.val.1.1,origin s) from
        Prod.ext rfl (at_first z.val.val.val.1.2 z.property)))⟩
  nat _ _ _ := rfl

def aOut : Hom (cut (innerTime.{u} s)) (total a) :=
  (Split.lift generic (tests.inclusion.comp a) (paramH s)).comp (toA s)

theorem toA_eq : (enter0 s).comp (toA.{u} s) = (incl (back s)).comp (incl (innerTime s)) :=
  Hom.ext fun z => Subtype.ext (Prod.ext
    (Prod.ext rfl (at_first z.val.val.val.1.2 z.property).symm) rfl)

def toB : Hom (cut (back.{u} s)) Sweep.A where
  app z := ⟨(((east s).app z.val).val.1.1,((east s).app z.val).val.2),
    ((east s).app z.val).property.trans (congrArg (tests.inclusion.comp Sweep.eval).app
      (show ((east s).app z.val).val.1 = (((east s).app z.val).val.1.1,constAt 0) from
        Prod.ext rfl z.property))⟩
  nat i j z := Subtype.ext (Prod.ext ((secondLeg s).nat i j z.val.val.1.1)
    ((raw.comp (carry s)).nat i j z.val))

def bOut : Hom (cut (back.{u} s)) (total b) where
  app z := ⟨((paramH s).app z.val.val.1.1,((toB s).app z).val.2),((toB s).app z).property⟩
  nat i j z := Subtype.ext (Prod.ext ((paramH s).nat i j z.val.val.1.1)
    ((raw.comp (carry s)).nat i j z.val))

theorem toB_eq : Sweep.beginAt.comp (toB.{u} s) = (east s).comp (incl (back s)) :=
  Hom.ext fun z => Subtype.ext (Prod.ext (Prod.ext rfl z.property.symm) rfl)

def cOut : Hom (E.{u} s) (total c) :=
  Sec.extend ((paramH s).comp (ps s)) ⟨raw.comp (Sweep.carry.comp (east s)),
    (congrArg (fun d => Hom.comp d (Sweep.carry.comp (east s)))
      (Sec.var generic tests.inclusion).lies).trans
      (congrArg (fun d => tests.inclusion.comp (Hom.comp d (east s))) Sweep.carry_over)⟩

theorem first_eqn : f.comp (aOut.{u} s) = (bOut s).comp (incl (innerTime s)) := by
  have h := (congrArg (fun v => Hom.comp v (toA s)) (carry_zero.{u} s).symm).trans
    (congrArg (raw.comp (carry s)).comp (toA_eq s))
  exact Hom.ext fun z => Subtype.ext (Prod.ext rfl (Hom.at h z))

theorem second_eqn : g.comp (bOut.{u} s) = (cOut s).comp (incl (back s)) := by
  have h := (congrArg (fun v => Hom.comp v (toB.{u} s)) Sweep.carry_zero.symm).trans
    (congrArg (raw.comp Sweep.carry).comp (toB_eq s))
  exact Hom.ext fun z => Subtype.ext (Prod.ext rfl (Hom.at h z))

def inner := assemble (innerTime.{u} s) (bOut s) (aOut s) (first_eqn s)

def outer := assemble (back.{u} s) (pair (cOut s) (front s)) (inner s)
  (show (next f g).comp (inner s) = _ from
    Hom.ext fun z => Prod.ext (Hom.at (second_eqn s) z) rfl)

abbrev rebuilt := (shaped f g rfl rfl s).comp (Families.over (paramH.{u} s) (region s))
def marked := assembly.tag.comp (outer.{u} s)

theorem marked_over : pointed.comp (marked.{u} s) = (rebuilt s).comp (proj (T s)) :=
  congrArg (fun d => Hom.comp d (outer s)) assembly.comm

def recover : Hom (E.{u} s) (total (rebuilt s)) :=
  Sec.extend (proj (T s)) ⟨raw.comp (marked s),
    (congrArg (fun d => Hom.comp d (marked s)) (Sec.var generic tests.inclusion).lies).trans
      (congrArg tests.inclusion.comp (marked_over s))⟩

end
end RSTT.Simplicial.DirectedUniverse.Triangle
