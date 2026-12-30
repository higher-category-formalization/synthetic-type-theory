import Semantics
import Lean.Elab.Command
import Lean.Util.CollectAxioms

#print axioms RSTT.Semantics.Valuations.reindex
#print axioms RSTT.Semantics.CwF.Tel.rebase_comp
#print axioms RSTT.Semantics.CwF.Tel.cartesian
#print axioms RSTT.Semantics.Relative.sound
#print axioms RSTT.Semantics.Relative.soundJ
#print axioms RSTT.Semantics.Relative.BasedTest.checked
#print axioms RSTT.Semantics.Relative.BasedTest.interpreted
#print axioms RSTT.Semantics.Relative.pointOn_sound
#print axioms RSTT.Semantics.Relative.Separation.not_constant
#print axioms Semantics.Coherence.Classifier.eta
#print axioms Semantics.Coherence.Classifier.lift_read
#print axioms Semantics.Coherence.Classifier.read_natural
#print axioms Semantics.Universes.Formation.sections_subst
#print axioms Semantics.Universes.Horn.compare

#print axioms RSTT.Semantics.Motives.no_erased_elim
#print axioms RSTT.Semantics.Restricted.factor_eq
#print axioms RSTT.Semantics.Restricted.telescope_eq
#print axioms RSTT.Semantics.Restricted.comparison
#print axioms RSTT.Semantics.Typed.pack_unpack
#print axioms RSTT.Semantics.Typed.lam_sub
#print axioms RSTT.Semantics.Typed.Path.determined
#print axioms RSTT.Semantics.Typed.J_sub
#print axioms RSTT.Semantics.Typed.relativeAt
#print axioms RSTT.Semantics.Typed.relativeIso
#print axioms RSTT.Semantics.Typed.extendHom
#print axioms RSTT.Semantics.Relative.Boundary.ofFormation
#print axioms RSTT.Semantics.Relative.Functions.beta
#print axioms RSTT.Semantics.Relative.Functions.Based.read_eliminate
#print axioms RSTT.Semantics.Relative.Functions.Based.independent
#print axioms RSTT.Semantics.Relative.Functions.Based.beta
#print axioms RSTT.Semantics.Relative.Functions.Based.same_of_derivations
#print axioms RSTT.Semantics.Relative.Functions.Based.congr
#print axioms RSTT.Semantics.Relative.Functions.Based.J_sub
#print axioms RSTT.Semantics.Relative.Functions.Based.J_ps
#print axioms RSTT.Semantics.Relative.Triangle.branches_valid
#print axioms RSTT.Semantics.Relative.Triangle.extend_valid
#print axioms RSTT.Semantics.Relative.Triangle.restrictExtend_valid
#print axioms RSTT.Semantics.Relative.Triangle.Functions.equation
#print axioms RSTT.Semantics.Relative.Triangle.Certificate.checked
#print axioms RSTT.Semantics.Relative.Contraction.instance46
#print axioms RSTT.Semantics.Relative.Contraction.witness_ps
#print axioms RSTT.Semantics.Relative.Contraction.witness_sub
#print axioms RSTT.Semantics.Relative.Happly.typed
#print axioms RSTT.Semantics.Relative.Happly.iso

open RSTT.Semantics.Graph

#print axioms beta
#print axioms Good.stable
#print axioms term_ps
#print axioms term_sub
#print axioms sound
#print axioms context
#print axioms independent
#print axioms agreement
#print axioms convert
#print axioms retraction
#print axioms inverse
#print axioms Triangle.equation
#print axioms Triangle.inclusion_at
#print axioms Triangle.projection_at
#print axioms instance46
#print axioms inverseOfRealizer
#print axioms Happly.iso
#print axioms Functions.lambda
#print axioms Functions.application
#print axioms Cover.include_shrink
#print axioms Cover.shrink_include
#print axioms full_product
#print axioms Limits.missing
#print axioms Examples.distinct_sections
#print axioms Examples.not_constant
#print axioms Segal.action_eq
#print axioms Segal.inverse
#print axioms Segal.criterion
#print axioms Examples.allSegal
#print axioms Examples.noSegalEvidence

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Semantics.Graph).isPrefixOf n then acc.push n else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
        throwError "{n} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} graph semantics declarations."
