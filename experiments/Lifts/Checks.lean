import Lifts
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Geometric
open Double Families Families.Covariant

universe u v w
example {A : Double.{u}} {E : Double.{v}} {W : Double.{w}}
    {p : Hom E A} {x y : Hom W A} (s : Strict p) (f : Directed x y) (a : Sec p x) :
    Lift.Terms f a := (s.lift f a).term

example {A : Double.{u}} {E : Double.{v}} {W : Double.{w}}
    {p : Hom E A} {x y : Hom W A} (s : Strict p) (f : Directed x y) (a : Sec p x) :
    Dhom.Terms f a (s.lift f a).endpoint := (s.lift f a).arrow.term

#print axioms Dhom.term_ofTerm
#print axioms Dhom.ofTerm_term
#print axioms Lift.pack_forget
#print axioms Lift.term_ofTerm
#print axioms Start.compare
#print axioms Start.name_input
#print axioms Lift.term_section
#print axioms Covariant.lifting
#print axioms wall_display
#print axioms Strict.ofUniversal
#print axioms Strict.outgoing
#print axioms Strict.idtoarr_toEq
#print axioms Discrete.horizontalConstant
#print axioms Certificate.typed
#print axioms Certificate.applies
#print axioms Certificate.target

#print axioms Covariant.Strict.eval
#print axioms Covariant.Strict.ofTarget_target
#print axioms Covariant.Strict.triangle
#print axioms Covariant.Strict.compose
#print axioms Covariant.Strict.segal
#print axioms Covariant.DisplayMap.natural
#print axioms Covariant.Strict.total_transport
#print axioms Covariant.Strict.pullback_transport
#print axioms Covariant.Based.term_roundtrip
#print axioms Covariant.Based.strict
#print axioms Covariant.Based.action
#print axioms Covariant.Based.homDiscrete
#print axioms Covariant.equalityDiscrete

#print axioms Covariant.Based.contraction
#print axioms Covariant.Based.fixed
#print axioms Covariant.Yoneda.beta
#print axioms Covariant.Yoneda.eta
#print axioms Covariant.Yoneda.atTerm
#print axioms Covariant.Yoneda.evaluate_extend
#print axioms Covariant.Yoneda.extend_evaluate

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.Families.Covariant).isPrefixOf (privateToUserName n) then acc.push n else acc)
    (#[] : Array Name)
  for n in [``Covariant.Based.contraction,
      ``Covariant.Based.fixed,
      ``Covariant.Yoneda.beta,
      ``Covariant.Yoneda.eta,
      ``Covariant.Yoneda.atTerm,
      ``Covariant.Yoneda.evaluate_extend,
      ``Covariant.Yoneda.extend_evaluate,
      ``Covariant.Strict.eval,
      ``Covariant.Strict.ofTarget_target,
      ``Covariant.Strict.triangle,
      ``Covariant.Strict.compose,
      ``Covariant.Strict.segal,
      ``Covariant.DisplayMap.natural,
      ``Covariant.Strict.total_transport,
      ``Covariant.Strict.pullback_transport,
      ``Covariant.Based.term_roundtrip,
      ``Covariant.Based.strict,
      ``Covariant.Based.action,
      ``Covariant.Based.homDiscrete,
      ``Covariant.equalityDiscrete,
      ``Dhom.term_ofTerm,
      ``Dhom.ofTerm_term,
      ``Lift.pack_forget,
      ``Lift.term_ofTerm,
      ``Start.compare,
      ``Start.name_input,
      ``Lift.term_section,
      ``Covariant.lifting,
      ``wall_display,
      ``Strict.ofUniversal,
      ``Strict.outgoing,
      ``Strict.idtoarr_toEq,
      ``Discrete.horizontalConstant,
      ``Certificate.typed,
      ``Certificate.applies,
      ``Certificate.target] do
    unless names.contains n do throwError "Missing declaration {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} Covariant declarations."
