import ModalUniverses.DiagramTransfer

/-! The based arrow object and the lift of the universal arrow from
the identity to itself as an object of the coslice. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
open RSTT.Simplicial.Transfer.Geometric RSTT.Simplicial.Families.Covariant
open RSTT.Simplicial.UniverseExtension Inverse
open RSTT.ModalSTT RSTT.ModalSTT.Directed
open Lock Rules OpenCodes.Geometry
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
namespace Diagrams.Yoneda
variable {C W Z : Double.{u+1}} (x : Hom Split.terminal.{u+1} C)

abbrev based := Sec.context (atEnd C 0) x
abbrev line := (Sec.var (atEnd C 0) x).map
abbrev target := (atEnd C 1).comp (line x)
abbrev edge := uncurry (line x)

theorem source : face (edge x) 0 = x.comp (Split.forget _) :=
  (Sec.var (atEnd C 0) x).lies

def root : Hom Split.terminal (based x) :=
  Sec.extend (.id _) ⟨curry (x.comp (fst _ _)),at_curry _ _⟩

theorem atRoot : (target x).comp (root x) = x := at_curry (x.comp (fst _ _)) 1

theorem refl : (edge x).comp (over (root x) intervalObject) = x.comp (fst _ _) :=
  uncurry_curry (x.comp (fst _ _))

def meet (A : Double.{u+1}) :
    Hom (prod (prod A intervalObject) intervalObject) (prod A intervalObject) where
  app z := (z.1.1,⟨fun i => min (z.1.2.fn i) (z.2.fn i),
    fun h => min_le_min (z.1.2.mono h) (z.2.mono h)⟩)
  nat _ _ _ := rfl

theorem meet_zero (A : Double.{u+1}) :
    (meet A).comp (pinAt _ 0) = (pinAt A 0).comp (fst _ _) :=
  Hom.ext fun _ => Prod.ext rfl (Transfer.Arrow.ext fun _ => min_eq_right (Fin.zero_le _))

theorem meet_one (A : Double.{u+1}) : (meet A).comp (pinAt _ 1) = .id _ :=
  Hom.ext fun _ => Prod.ext rfl (Transfer.Arrow.ext fun _ => min_eq_left (Fin.le_last _))

def extendAlong : Hom (prod (based x) intervalObject) (based x) :=
  Sec.extend (Split.forget _) ⟨curry ((edge x).comp (meet _)),by
    refine (at_curry _ 0).trans ?_
    exact (congrArg (edge x).comp (meet_zero _)).trans
      (congrArg (fun f => Hom.comp f (fst _ _)) (source x))⟩

theorem restricts : (target x).comp (extendAlong x) = edge x :=
  (at_curry ((edge x).comp (meet _)) 1).trans (congrArg (edge x).comp (meet_one _))

theorem based_ext {f g : Hom W (based x)}
    (h : (edge x).comp (over f intervalObject) = (edge x).comp (over g intervalObject)) :
    f = g := by
  have e : (line x).comp f = (line x).comp g :=
    (curry_uncurry ((line x).comp f)).symm.trans ((congrArg curry h).trans (curry_uncurry ((line x).comp g)))
  exact Hom.ext fun z => Subtype.ext (Prod.ext rfl (Hom.at e z))

theorem path (f : Hom W (prod (based x) intervalObject)) :
    (edge x).comp (over ((extendAlong x).comp f) intervalObject) =
      ((edge x).comp (meet _)).comp (over f intervalObject) :=
  congrArg (fun g => Hom.comp g (over f intervalObject)) (uncurry_curry ((edge x).comp (meet _)))

theorem origin : face (extendAlong x) 0 = (root x).comp (Split.forget _) := by
  apply based_ext
  have h : (meet (based x)).comp (over (pinAt _ 0) intervalObject) =
      (pinAt (based x) 0).comp (fst _ _) :=
    Hom.ext fun _ => Prod.ext rfl (Transfer.Arrow.ext fun _ => min_eq_left (Fin.zero_le _))
  refine (path x _).trans ((congrArg (edge x).comp h).trans ?_)
  exact (congrArg (fun f => Hom.comp f (fst _ _)) (source x)).trans
    (congrArg (fun f => Hom.comp f (over (Split.forget _) intervalObject)) (refl x).symm)

theorem finish : face (extendAlong x) 1 = .id _ := by
  apply based_ext
  have h : (meet (based x)).comp (over (pinAt _ 1) intervalObject) = .id _ :=
    Hom.ext fun _ => Prod.ext rfl (Transfer.Arrow.ext fun _ => min_eq_right (Fin.le_last _))
  exact (path x _).trans (congrArg (edge x).comp h)

end Diagrams.Yoneda
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
