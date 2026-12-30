import DirectedUniverse.Restriction

/-!
# Ordinary univalence of the space codes

Based path induction with the ambient vertical path display gives the
comparison to equivalences of the decoded families. This comparison is
a weak equivalence by projecting to the target code.
-/
open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Ordinary
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev T := terminalMap Spaces.{u}
abbrev P := Vertical.paths T.{u}

theorem valid : Valid P.{u} := Vertical.valid
  ((isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalObj _).mpr fibrant)

theorem eqv_fib : Fib eqv.{u} :=
  Maps.equivalences_fib _ _ VerticalUA.validQ VerticalUA.validR

def flatten := pair (Sec.drop T.{u} T) (Sec.var T T).map

def motive :=
  (codes.comp (flatten.comp P.{u}.q)).comp (Sec.var P.source (.id _)).map

def datum : Sec eqv.{u} (motive.comp (P.reflAt (.id _))) :=
  ⟨VerticalUA.e.map.comp embed,
    (congrArg (fun f => Maps.endpoints.comp (Hom.comp f embed)) VerticalUA.e.lies).trans
      (congrArg (codes.comp flatten).comp P.factors.symm)⟩

def j : P.Solution eqv.{u} := valid.solution eqv_fib

def allPaths : Hom P.{u}.H (Sec.context P.source (.id _)) := Sec.extend P.source ⟨.id _,rfl⟩

def ua := (Paths.eliminate j datum.{u}).map.comp allPaths

theorem ua_over : eqv.comp ua.{u} = codes.comp (flatten.comp P.q) :=
  congrArg (fun f => Hom.comp f allPaths) (Paths.eliminate j datum).lies

theorem ua_beta : ua.comp P.{u}.r = VerticalUA.e.map.comp embed := by
  have h : allPaths.comp P.{u}.r = P.reflAt (.id _) :=
    Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at P.src z) rfl)
  exact (congrArg (Paths.eliminate j datum).map.comp h).trans
    (congrArg Sec.map (Paths.beta j datum))

def comparison : Hom P.{u}.H (Sec.context eqv codes) :=
  Sec.extend (flatten.comp P.q) ⟨ua,ua_over⟩

theorem weak : Levelwise comparison.{u} := by
  obtain ⟨M,c⟩ := compatible.{u+1}
  let _ := M
  have s : map P.{u}.r ≫ map P.source = 𝟙 _ := congrArg map P.src
  have t : map P.{u}.r ≫ map P.target = 𝟙 _ := congrArg map P.tgt
  have : WeakEquivalence (map P.{u}.source) :=
    ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr valid.based)).2
  have : WeakEquivalence (map P.{u}.r) := weakEquivalence_of_postcomp_of_fac s
  have : WeakEquivalence (map P.{u}.target) := weakEquivalence_of_precomp_of_fac t
  have : WeakEquivalence (map second.{u}) :=
    ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr second_triv)).2
  have k : map comparison.{u} ≫ map second = map P.target := rfl
  unfold Levelwise
  rw [← c.weak,← weakEquivalence_iff]
  exact weakEquivalence_of_postcomp_of_fac k

def term : Sec eqv.{u} ((codes.comp flatten).comp (Sec.drop P.q (.id _))) :=
  ⟨ua.comp (Sec.var P.q (.id _)).map,
    (congrArg (fun f => Hom.comp f (Sec.var P.q (.id _)).map) ua_over).trans
      (congrArg (codes.comp flatten).comp (Sec.var P.q (.id _)).lies)⟩

def square : Comparison comparison.{u} (Fibers.total term) where
  source := Maps.rebase _ ⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩
  target := {
    hom := ⟨fun z => ⟨(⟨z.val.1,rfl⟩,z.val.2),z.property⟩,fun _ _ _ => rfl⟩
    inv := ⟨fun z => ⟨(flatten.app z.val.1,z.val.2),z.property⟩,fun _ _ _ => rfl⟩
    left _ := rfl
    right _ := rfl }
  comm _ := rfl

abbrev R := Vertical.paths (sum P.{u}.q VerticalUA.T.q)

theorem validR : Valid R.{u} := Vertical.valid (sum_fib valid.endpoints VerticalUA.validT.endpoints)

theorem univalence : Nonempty (Fibers.equivSection VerticalUA.T term.{u} R) :=
  (Fibers.equiv_iff _ valid.endpoints VerticalUA.validT validR).mpr
    ((weak_size.{u+1,0} square).mp weak)

theorem witnesses : Triv (Fibers.proofs VerticalUA.T term.{u} R) :=
  Fibers.witnesses _ valid.endpoints VerticalUA.validT validR ((weak_size.{u+1,0} square).mp weak)

end
end RSTT.Simplicial.DirectedUniverse.Ordinary
