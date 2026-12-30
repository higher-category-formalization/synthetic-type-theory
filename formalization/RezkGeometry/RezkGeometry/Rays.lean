import RezkGeometry.Rezk
import GroupoidTransfer

/-! The direction of the line matters. RS discreteness uses evaluation at zero. -/
namespace RSTT.Simplicial.Split.Classified
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison RSTT.RezkComparison.Fillers
open Pasting External
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {X W V : Double.{u}} (h : IsReedyFibrant (obj X))

open Internal
namespace Rays

abbrev pinAt := (objVar h).comp (fst (objects h).total Lower.K)
abbrev family :=
  Tagged.Ty.extension Lower.inside (T h (prod (objects h).total Line)) ⟨pinAt h,rfl⟩

def localForm (t : IsType B (.nil : Ctx sig 0 0) Free.X) :
    IsType B .nil (isLocal Free.X) :=
  .piF t (constantLine t.newest).start.form.isContr

theorem name : Named (@(model h).table) (envX h)
    (rays (Free.X.sub TSub.shift) (.var 0)) (family h) :=
  .ext Lower.inside (FreeSegal.Transport.enter (model h) WF.nil (nameY h) (F := line))
    (.var _ 0)

theorem local_test : Valid h (isLocal Free.X) ↔ Triv (family h).projection :=
  (root_test h (localForm baseForm) (.pi (nameX h) (Open.Relative.contr_name WF.nil (name h)))).trans
    ((universal (objects h) (Open.Relative.contr (family h))).trans (contraction (family h)))

theorem local_iff : Valid h (isDiscrete Free.X) ↔ Valid h (isLocal Free.X) := by
  let t := discreteForm baseForm
  let d := localForm baseForm
  constructor
  · intro r
    refine External.Real.withTerm d t r ?_
    have q := t.newest
    rw [isDiscrete_sub] at q
    rw [isLocal_sub]
    exact localOfDiscrete q.witness
  · intro r
    refine External.Real.withTerm t d r ?_
    have q := d.newest
    rw [isLocal_sub] at q
    rw [isDiscrete_sub]
    exact discreteOfLocal q.witness

abbrev value := (fresh (family h).forget).map
def path (s : Hom W (family h).total) := uncurry ((value h).comp s)

theorem starts (s : Hom W (family h).total) :
    src (path h s) = (objVar h).comp ((family h).projection.comp s) := by
  have t := Pasting.wall h Lower.inside (pinAt h) s
  exact Hom.ext fun {m n} z => Hom.at t (z,⟨.atom (0 : Fin (m+2)),.atom trivial,rfl⟩)

def assemble (d : Pasting.Path W X) : Hom W (family h).total :=
  fill h Lower.inside (pinAt h) (Presentation.vertex h (src d)) d (by
    apply Hom.ext
    intro m n u
    exact congrArg d.app (Prod.ext rfl (Subtype.ext (Eq.symm u.2.property.2))))

theorem recover (d : Pasting.Path W X) : path h (assemble h d) = d :=
  fill_open h Lower.inside (pinAt h) _ _ _

theorem injective {b c : Hom W (family h).total} (r : path h b = path h c) : b = c := by
  apply Pasting.inject h Lower.inside (pinAt h) _ r
  apply Presentation.objects_ext
  exact (starts h b).symm.trans ((congrArg src r).trans (starts h c))

def asPower : Double.Equiv (family h).total (Double.power Line X) where
  hom := value h
  inv := assemble h (uncurry (.id _))
  left := by
    let v := assemble h (uncurry (Hom.id (Double.power Line X)))
    have t : path h (v.comp (value h)) = path h (.id _) :=
      congrArg (fun f => Hom.comp f (over (value h) Line)) (recover h (uncurry (Hom.id _)))
    exact fun {_ _} z => Hom.at (injective h t) z
  right := fun z => Hom.at (uncurry_inj (recover h (uncurry (Hom.id (Double.power Line X))))) z

def compare : Comparison (family h).projection (Pasting.Finite.first X) where
  source := asPower h
  target := Presentation.objectIso h
  comm z := Hom.at ((starts h (.id _)).symm.trans (Pasting.Finite.first_at (value h)).symm) z

theorem discrete :
    Valid h (isDiscrete Free.X) ↔ Groupoidal.DiscreteTest (obj X) :=
  (local_iff h).trans ((local_test h).trans ((rectangleTest _).symm.trans
    ((compare h).test.trans ((rectangleTest _).trans (Pasting.Finite.first_iff X)))))

end Rays

end
end RSTT.Simplicial.Split.Classified
