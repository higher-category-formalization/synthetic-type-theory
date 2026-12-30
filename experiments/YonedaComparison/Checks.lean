import YonedaComparison
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.YonedaComparison

#print axioms Local.typed
#print axioms Local.computes
#print axioms Local.natural
#print axioms Local.endpointTerm
#print axioms Code.typed
#print axioms Code.ev_run
#print axioms Code.send_at
#print axioms Program.computeTyped
#print axioms Program.recoverTyped
#print axioms Program.Script.internal
#print axioms Program.Script.strict
#print axioms Program.computePath
#print axioms Program.recoverPath
#print axioms Program.internalEquiv
#print axioms Program.compute_run
#print axioms Program.recover_run
#print axioms OnNerves.evaluation
#print axioms OnNerves.inverse
#print axioms OnNerves.evaluation_inverse
#print axioms OnNerves.inverse_evaluation
#print axioms OnNerves.exists_unique

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.Transfer.YonedaComparison).isPrefixOf (privateToUserName n)
      then acc.push n else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} Yoneda comparison declarations."

/- Follow definitions and proof bodies through the imported modules.
Require both scripts in each conclusion and reject prior proofs
of the two inverse laws. -/
open Lean in
run_cmd do
  let env ← getEnv
  for root in [``Program.internalEquiv, ``OnNerves.exists_unique] do
    let mut deps : NameSet := {}
    let mut via : NameMap Name := {}
    let mut work := #[root]
    while let some n := work.back? do
      work := work.pop
      if deps.contains n then continue
      deps := deps.insert n
      let some ci := env.checked.get.find? n | throwError "Missing declaration {n}"
      let mut children := ci.type.getUsedConstants
      if let some body := ci.value? (allowOpaque := true) then
        children := children ++ body.getUsedConstants
      for v in children do
        if !deps.contains v then via := via.insert v n
      work := work ++ children
    let required := if root == ``Program.internalEquiv then
      [``Program.Script.internal, ``Program.computePath, ``Program.recoverPath,
        ``Segal.Yoneda.Direct.component]
    else
      [``Program.Script.strict,
        ``Code.run,
        ``Local.run,
        ``Local.computes,
        ``Code.send_at,
        ``OnNerves.Diagram.image,
        ``OnNerves.Diagram.onElements,
        ``Program.componentPath,
        ``OnNerves.compute_compare,
        ``OnNerves.recover_compare]
    for n in [``Program.computeProof, ``Program.recoverProof] ++ required do
      unless deps.contains n do throwError "Missing dependency {n}"
    for n in [``Segal.Yoneda.theorem91, ``Segal.Yoneda.Direct.inverse,
        ``NerveYoneda.Yoneda.evaluation_inverse,
        ``NerveYoneda.Yoneda.inverse_evaluation,
        ``NerveYoneda.Yoneda.restrict_extend,
        ``NerveYoneda.Yoneda.extend_restrict,
        ``NerveYoneda.Contraction.evaluate_extend,
        ``NerveYoneda.Contraction.extend_evaluate,
        ``Families.LiftComparison.Representable.left,
        ``Families.LiftComparison.Representable.right,
        ``Families.LiftComparison.Representable.target,
        ``Families.Covariant.Yoneda.evaluate_extend,
        ``Families.Covariant.Yoneda.extend_evaluate,
        ``Families.LiftComparison.OrdinaryYoneda.evaluation_inverse,
        ``Families.LiftComparison.OrdinaryYoneda.inverse_evaluation] do
      if deps.contains n then
        let mut path := #[n]
        let mut t := n
        while let some k := via.find? t do
          path := path.push k
          t := k
        throwError "Unexpected use of prior law {path}"
  logInfo "Both conclusions use both scripts independently of previous inverse laws."

open RSTT.Simplicial.Transfer.Geometric NerveYoneda NerveYoneda.Family in
example {C : Cat} {i : C.Obj} (F : Family C) (a : F.obj i) :
    ∃ g : NatMap (represent i) F, g.app i (Between.id i) = a :=
  let ⟨g, e, _⟩ := OnNerves.exists_unique (F := F) a
  ⟨g, e⟩
