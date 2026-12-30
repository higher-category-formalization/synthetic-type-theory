import ReedyModal.Indexed

/-! A single generic choice realizes dependent modal elimination in all
reindexed contexts. The branch is a section on the uncorrected display. -/
open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Transfer.Geometric Families.Covariant Inverse Transport
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

namespace Resolved
variable {B E X Y : Double.{u}} {p : Hom E B}
namespace Introduction
variable {W V : Double.{u}} (R : Introduction p) (m : Hom Y V)

abbrev base := proj R.drop V
abbrev index := Sec.drop p (R.base (V := V))
abbrev restricted := (ev R.drop V).comp (R.introAt (R.base (V := V)))
abbrev branch := Sec.drop m R.restricted
abbrev casesMap := dependent R.index (R.branch m)
abbrev anchor := R.base.comp (R.casesMap m)
abbrev motive := (ev R.drop V).comp (lift R.drop R.base (R.casesMap m))

def packAt {a : Hom X (Params R.drop V)} :
    Hom (Sec.context p (R.base.comp a)) (Sec.context R.index a) :=
  Sec.extend (Sec.drop _ _) ⟨lift p R.base a,rfl⟩

def unpackAt {a : Hom X (Params R.drop V)} :
    Hom (Sec.context R.index a) (Sec.context p (R.base.comp a)) :=
  Sec.extend (Sec.drop _ _) ⟨(Sec.var p R.base).map.comp (Sec.var R.index a).map,by
    apply Hom.ext; intro k l z
    exact z.val.2.property.trans (congrArg R.base.app z.property)⟩

theorem pack_unpackAt {a : Hom X (Params R.drop V)} :
    (R.packAt (a := a)).comp R.unpackAt = .id _ := by
  apply Hom.ext; intro k l z
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext z.property.symm rfl)))

def read {a : Hom X (Params R.drop V)} (t : Sec (R.casesMap m) a) :
    Sec m (R.restricted.comp (lift p R.base a)) :=
  ⟨(Sec.var m R.restricted).map.comp ((untranspose t).map.comp R.packAt),by
    apply Hom.ext; intro k l z
    exact ((untranspose t).map.app (R.packAt.app z)).property.trans
      (congrArg R.restricted.app (Hom.at (untranspose t).lies _))⟩

def datum : Sec m ((R.motive m).comp (R.introAt (R.anchor m))) :=
  R.read m (a := R.casesMap m) ⟨.id _,rfl⟩

structure Solution where
  run : Sec m (R.motive m)
  beta : run.pull (R.introAt (R.anchor m)) = R.datum m

theorem solvable (hp : Objectwise p) (hd : Objectwise R.drop) (hm : Fib m) : Nonempty (R.Solution m) := by
  obtain ⟨s,e,h⟩ := R.eliminate_lift hp hd (R.anchor m) hm (R.datum m).map
    (R.motive m) (R.datum m).lies
  exact ⟨⟨⟨s,h⟩,Sec.ext e⟩⟩

variable {R m} {a : Hom X B} {b : Hom (Sec.context R.drop a) V}

def write (d : Sec m (b.comp (R.introAt a))) :
    Body (R.branch m) R.index (encode b).map :=
  ⟨Sec.extend (Sec.var _ _).map ⟨d.map.comp R.unpackAt,by
    have e : m.comp d.map = R.restricted.comp (lift p R.base (encode b).map) :=
      d.lies.trans (congrArg (fun f => Hom.comp f (R.introAt a)) (compute b).symm)
    refine (congrArg (fun t => Hom.comp t (R.unpackAt (a := (encode b).map))) e).trans ?_
    exact congrArg (fun t => R.restricted.comp ((Sec.var R.index (encode b).map).map.comp t))
      R.pack_unpackAt⟩,rfl⟩

def classify (d : Sec m (b.comp (R.introAt a))) : Sec (R.casesMap m) (encode b).map :=
  transpose (write d)

theorem computes (d : Sec m (b.comp (R.introAt a))) :
    (R.read m (classify d)).map = d.map := by
  exact congrArg (fun t => (Sec.var m R.restricted).map.comp
    (t.map.comp (R.packAt (a := (encode b).map)))) (Split.beta (write d))

def specialize (d : Sec m (b.comp (R.introAt a))) :
    Hom (Sec.context R.drop a) (Sec.context R.drop (R.anchor m)) :=
  Sec.extend ((classify d).map.comp (Sec.drop _ _)) (Sec.var _ _)

theorem specializes (d : Sec m (b.comp (R.introAt a))) :
    (R.motive m).comp (specialize d) = b := by
  refine Eq.trans ?_ (compute b)
  refine congrArg (ev R.drop V).comp (a₁ := (lift R.drop R.base (R.casesMap m)).comp (specialize d)) ?_
  apply Hom.ext; intro k l z
  exact Subtype.ext (Prod.ext (Hom.at (classify d).lies z.val.1) rfl)

def eliminate (s : R.Solution m) (d : Sec m (b.comp (R.introAt a))) : Sec m b :=
  ⟨s.run.map.comp (specialize d), (congrArg (fun t => Hom.comp t (specialize d)) s.run.lies).trans
    (specializes d)⟩

theorem beta (s : R.Solution m) (d : Sec m (b.comp (R.introAt a))) :
    (eliminate s d).pull (R.introAt a) = d := by
  apply Sec.ext
  refine Eq.trans ?_ (computes d)
  exact congrArg (fun t => t.map.comp (lift p (R.anchor m) (classify d).map)) s.beta

theorem classify_pull (d : Sec m (b.comp (R.introAt a))) (g : Hom W X) :
    (classify (R := R) (a := a.comp g) (b := b.comp (lift R.drop a g))
      (d.pull (lift p a g))).map = (classify d).map.comp g := by
  apply Hom.ext; intro k l x
  apply Split.Cell.ext (Hom.at (name_pull b g) x)
  intro r t i j y h h'
  apply Subtype.ext
  exact Prod.ext rfl (congrArg d.map.app (Subtype.ext (Prod.ext (g.nat i j x) rfl)))

theorem natural (s : R.Solution m) (d : Sec m (b.comp (R.introAt a))) (g : Hom W X) :
    eliminate s (a := a.comp g) (b := b.comp (lift R.drop a g)) (d.pull (lift p a g)) =
      (eliminate s d).pull (lift R.drop a g) := by
  apply Sec.ext; apply Hom.ext; intro k l z
  exact congrArg s.run.map.app (Subtype.ext (Prod.ext (Hom.at (classify_pull d g) z.val.1) rfl))

end Introduction
end Resolved
end
end RSTT.Simplicial.DirectedUniverse.Modal
