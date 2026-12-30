import FamilyTransfer
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.YonedaComparison

#print axioms Geometric.Nerves.map_seq
#print axioms Families.Covariant.Certificate.typed
#print axioms Families.Covariant.Strict.compose
#print axioms Families.LiftComparison.criterion
#print axioms Families.LiftComparison.Elements.value
#print axioms Families.LiftComparison.Representable.compare
#print axioms Families.LiftComparison.OrdinaryYoneda.decode_encode
#print axioms Program.Script.internal
#print axioms Program.Script.strict
#print axioms Program.internalEquiv
#print axioms OnNerves.exists_unique
#print axioms FinStar.representable
#print axioms FinStar.realizes_rep
#print axioms FinStar.totalSegal
#print axioms FinStar.code_value
#print axioms FinStar.evaluated_endpoint
#print axioms FinStar.reindex
#print axioms FinStar.base_change
#print axioms FinStar.vertical_composite
#print axioms FinStar.permutation
#print axioms FinStar.no_retraction
#print axioms FinStar.execute_evaluation
#print axioms FinStar.execute_inverse
#print axioms FinStar.unique
#print axioms FinStar.lift_is_yoneda
#print axioms FinStar.two_endomorphisms

/- Select the declarations by their defining module, including private
and generated declarations in the inherited mathematical namespaces. -/
open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`FamilyTransfer).isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push n else acc)
    (#[] : Array Name)
  for n in [``Geometric.Nerves.map_seq, ``Families.Covariant.Strict.compose,
      ``Families.LiftComparison.criterion, ``Program.internalEquiv,
      ``OnNerves.exists_unique, ``FinStar.permutation, ``FinStar.unique] do
    unless names.contains n do throwError "Missing {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in FamilyTransfer."

/- The internal proof is polymorphic in the list of signature arities.
The diagram fragment's independent evaluator uses the bare language. -/
open RSTT RSTT.Ordinary Segal in
noncomputable example {decls : List (Arity sig)} {n m : Nat}
    {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
    {A : Ty sig n m} {P : Ty sig n (m+1)} {x : Tm sig n m}
    (C : Segal.Covariant B Γ A P) (X : HasType B Γ x A) (w : WeakFunext B Γ) :
    Witness B Γ ((Segal.Yoneda.maps A x P).isEquiv (fiberAt P x) (Segal.Yoneda.evid x)) :=
  Program.internalEquiv C X w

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

/- Check proof dependencies through imported declarations, including opaque bodies. -/
open Lean Families.Covariant Families.LiftComparison YonedaComparison in
run_cmd do
  let env ← getEnv
  let tests := [
    (``FinStar.evaluated_endpoint,
      [``Strict.eval, ``Certificate.applies, ``Elements.lift_map, ``NerveYoneda.Family.lift_value]),
    (``FinStar.vertical_composite, [``Strict.compose, ``Elements.lift_map]),
    (``FinStar.permutation, [``Elements.lift_map, ``NerveYoneda.Family.lift_value]),
    (``FinStar.two_endomorphisms,
      [``OnNerves.inverse_evaluation, ``Program.Script.strict, ``Program.recoverProof]),
    (``FinStar.unique,
      [``OnNerves.evaluation_inverse, ``Program.computeProof, ``Program.recoverProof]),
    (``FinStar.lift_is_yoneda, [``OnNerves.inverse_evaluation, ``Elements.lift_map])]
  for (root, required) in tests do
    let mut deps : NameSet := {}
    let mut work := #[root]
    while let some n := work.back? do
      work := work.pop
      if deps.contains n then continue
      deps := deps.insert n
      let some ci := env.checked.get.find? n | throwError "Missing declaration {n}"
      work := work ++ ci.type.getUsedConstants
      if let some body := ci.value? (allowOpaque := true) then
        work := work ++ body.getUsedConstants
    for n in required do
      unless deps.contains n do throwError "{root} does not use {n}"
  logInfo m!"Verified {tests.length} proof dependency checks."
