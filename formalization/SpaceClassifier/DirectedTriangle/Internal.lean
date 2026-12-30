import DirectedTriangle.Prescribed

/-! The two-arrow equivalence in the split model over three codes. -/
open CategoryTheory HomotopicalAlgebra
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


namespace Two

section General
variable {X E : Double.{u}} (s t : Hom E X)

def triples := pair ((pair s t).comp (Sec.drop s t))
  (t.comp (Sec.var s t).map)

theorem triples_fib (h : Fib (pair s t)) : Fib (triples s t) := by
  apply (hornTest _).mp
  intro m n j l r e
  let i := hornMap m n j
  let x := (fst _ _).comp r
  let y := (snd _ _).comp r
  obtain ⟨p,hp,ep⟩ := (hornTest _).mpr h m n j ((Sec.drop s t).comp l) x
    (congrArg (fst _ _).comp e)
  have k : (pair s t).comp ((Sec.var s t).map.comp l) = (pair (t.comp p) y).comp i :=
    Hom.ext fun z => Prod.ext ((Hom.at (Sec.var s t).lies (l.app z)).trans
      (congrArg t.app (Hom.at hp.symm z))) (Hom.at (congrArg (snd _ _).comp e) z)
  obtain ⟨q,hq,eq⟩ := (hornTest _).mpr h m n j _ _ k
  refine ⟨Sec.extend p ⟨q,congrArg (fst _ _).comp eq⟩,?_,?_⟩
  · exact Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at hp z) (Hom.at hq z))
  · exact Hom.ext fun z => Prod.ext (Hom.at ep z) (Hom.at (congrArg (snd _ _).comp eq) z)

end General

abbrev domain := (triples Action.start Action.finish).comp (elbows.hom.comp forget.{u})
abbrev codomain := triples src.{u} tgt

theorem endpoints : codomain.comp action.{u} = domain := rfl

theorem domain_fib : Fib domain.{u} := by
  have a : Fib (elbows.hom.comp forget.{u}) := by
    apply (hornTest _).mp
    intro m n j x y e
    obtain ⟨M,C⟩ := compatible.{u+1}
    let _ := M
    have p : Fib forget.{u} := (C.fib _).mp ((mem_trivialFibrations_iff _).mp
      ((C.triv _).mpr Triangle.trivial)).1
    obtain ⟨z,a,b⟩ := (hornTest _).mpr p m n j x (elbows.inv.comp y)
      (Hom.ext fun w => (elbows.left _).symm.trans (congrArg elbows.inv.app (Hom.at e w)))
    exact ⟨z,a,Hom.ext fun w => (congrArg elbows.hom.app (Hom.at b w)).trans (elbows.right _)⟩
  have w := isReedyFibration_comp a (triples_fib Action.start Action.finish Action.arrow_fib)
  exact w

theorem codomain_fib : Fib codomain.{u} :=
  triples_fib src tgt (pull_fibration _ Action.codes Maps.endpoints_fib)

def term : Sec codomain.{u} ((Hom.id _).comp (Sec.drop domain (.id _))) :=
  ⟨action.comp (Sec.var domain (.id _)).map,(Sec.var domain (.id _)).lies⟩

def compare_term : Comparison (Fibers.total term.{u}) action where
  source := ⟨(Sec.var domain (.id _)).map, Sec.extend domain ⟨.id _,rfl⟩,
    fun z => Subtype.ext (Prod.ext z.property rfl), fun _ => rfl⟩
  target := ⟨(Sec.var codomain (.id _)).map, Sec.extend codomain ⟨.id _,rfl⟩,
    fun z => Subtype.ext (Prod.ext z.property rfl), fun _ => rfl⟩
  comm _ := rfl

abbrev Q := Vertical.paths codomain.{u}
abbrev R := Vertical.paths (sum domain.{u} Q.q)

theorem valid : Valid R.{u} :=
  Vertical.valid (sum_fib domain_fib (Vertical.valid codomain_fib).endpoints)

theorem internal : Nonempty (Fibers.equivSection Q term.{u} R) :=
  (Fibers.equiv_iff _ domain_fib (Vertical.valid codomain_fib) valid).mpr
    ((weak_size.{u+1,0} compare_term).mpr directed_two)

theorem witnesses : Triv (Fibers.proofs Q term.{u} R) :=
  Fibers.witnesses _ domain_fib (Vertical.valid codomain_fib) valid
    ((weak_size.{u+1,0} compare_term).mpr directed_two)

end Two

end
end RSTT.Simplicial.DirectedUniverse.Triangle
