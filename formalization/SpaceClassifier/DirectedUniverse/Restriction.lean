import DirectedUniverse.Inclusion
import UniverseExtension.VerticalUnivalence

/-!
# Restriction of the equivalence classifier to spaces

Over a space code, every equivalent code factors through the subuniverse.
The proof lifts the source along the embedding, starting at the identity
equivalences. These identities form an acyclic cofibration in the object
of all equivalences whose target is a space.
-/
open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Ordinary
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Maps
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev eqv := equivalences VerticalUA.Q.{u} VerticalUA.R
abbrev src := left.comp eqv.{u}
abbrev tgt := right.comp eqv.{u}
abbrev project := Sec.drop tgt.{u} embed
abbrev forgetTarget := (Sec.var tgt.{u} embed).map
abbrev sourceName := src.comp forgetTarget.{u}

theorem target_triv : Triv project.{u} :=
  pull_triv embed (second_trivial _ _ VerticalUA.validQ VerticalUA.validR)

def reflexive : Sec tgt.{u} embed :=
  ⟨VerticalUA.e.map.comp embed,congrArg (fun f => target.comp (Hom.comp f embed)) VerticalUA.e.lies⟩

def sectionId : Hom Spaces.{u} (Sec.context tgt embed) := Sec.extend (.id _) reflexive

theorem source_id : embed.comp (.id _) = sourceName.comp sectionId.{u} :=
  (congrArg (fun f => source.comp (Hom.comp f embed)) VerticalUA.e.lies).symm

/-- A section of a trivial fibration is an acyclic cofibration. -/
theorem section_lifts {E B X Y : Double.{u}} {p : Hom E B} {i : Hom B E}
    (hp : Triv p) (h : p.comp i = .id _) {q : Hom X Y} (hq : Fib q) : Lifts i q := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have e : map i ≫ map p = 𝟙 _ := congrArg map h
  have : WeakEquivalence (map p) :=
    ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr hp)).2
  have : WeakEquivalence (map i) := weakEquivalence_of_postcomp_of_fac e
  have : Cofibration (map i) := by
    rw [cofibration_iff,c.cof]
    refine (show Mono (map i) from ⟨?_⟩)
    intro Z f g k
    simpa only [Category.assoc,e,Category.comp_id] using congrArg (fun t => t ≫ map p) k
  have : Fibration (map q) := (c.fib _).mpr hq
  exact (lifting _ _).mpr inferInstance

theorem factors :
    ∃ f : Hom (Sec.context tgt.{u} embed) Spaces, embed.comp f = sourceName := by
  obtain ⟨f,_,h⟩ := section_lifts target_triv
    (show project.comp sectionId.{u} = .id _ from rfl) embed_fib (.id _) _ source_id
  exact ⟨f,h⟩

def liftSource := Classical.choose factors.{u}

theorem over : embed.comp liftSource.{u} = sourceName := Classical.choose_spec factors

abbrev codes := tensor embed.{u} embed
abbrev restricted := Sec.drop eqv.{u} codes
abbrev second := (snd _ _).comp restricted.{u}

def toOne : Hom (Sec.context eqv.{u} codes) (Sec.context tgt embed) :=
  Sec.extend second ⟨(Sec.var eqv codes).map,congrArg Maps.right.comp (Sec.var eqv codes).lies⟩

def toBoth : Hom (Sec.context tgt.{u} embed) (Sec.context eqv codes) :=
  Sec.extend (pair liftSource project) ⟨forgetTarget,Hom.ext fun z =>
    Prod.ext (Hom.at over z).symm (Hom.at (Sec.var tgt embed).lies z)⟩

theorem one_two : toOne.comp toBoth.{u} = .id _ := rfl

theorem two_one : toBoth.comp toOne.{u} = .id _ := by
  have e : liftSource.comp toOne.{u} = (fst _ _).comp restricted :=
    cancel ((congrArg (fun f => Hom.comp f toOne) over).trans
      (congrArg left.comp (Sec.var eqv codes).lies))
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Prod.ext (Hom.at e z) rfl) rfl)

def compare : Comparison second.{u} project where
  source := ⟨toOne,toBoth,Hom.at two_one, Hom.at one_two⟩
  target := ⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩
  comm _ := rfl

theorem second_triv : Triv second.{u} :=
  (rectangleTest _).mp fun m n => (compare.lifts _).mpr ((rectangleTest _).mpr target_triv m n)

end
end RSTT.Simplicial.DirectedUniverse.Ordinary
