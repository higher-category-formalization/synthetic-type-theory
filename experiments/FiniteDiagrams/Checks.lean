import FiniteDiagrams
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.RezkComparison
open RSTT.Simplicial.Split.Parameter.Pasting
open RSTT.Simplicial.Split.Parameter.Pasting.Finite

#print axioms Finite.Data.pull
#print axioms Finite.Data.src_l12
#print axioms Finite.Data.tgt_l12
#print axioms Finite.Data.src_r01
#print axioms Finite.Data.tgt_r01
#print axioms Finite.face01
#print axioms Finite.face02
#print axioms Finite.face12
#print axioms Finite.at_start
#print axioms Finite.at_finish
#print axioms Finite.equiv
#print axioms Finite.natural
#print axioms Finite.source_at
#print axioms Finite.edge_at
#print axioms Finite.sourceIso
#print axioms Finite.edgeIso
#print axioms Finite.firstIso
#print axioms Finite.identity_at
#print axioms Finite.source_identity
#print axioms Finite.edge_identity
#print axioms Finite.source_iff
#print axioms Finite.first_iff
#print axioms Finite.edge_iff

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`FiniteDiagrams]
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if roots.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!)
      then acc.push n else acc) (#[] : Array Name)
  if names.isEmpty then throwError "No declarations selected"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in FiniteDiagrams."

/- Follow values including opaque proofs. Stop at external library declarations. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``Finite.equiv,
      [``Finite.read_build,
       ``Finite.read_injective,
       ``Weight.glue,
       ``Weight.ext,
       ``Weight.glue_edge,
       ``Weight.glue_left,
       ``Weight.glue_right]),
    (``Finite.left_iff,
      [``Weight.first_iff,
       ``Finite.face01,
       ``Finite.face02,
       ``Finite.at_start,
       ``RSTT.Simplicial.Transfer.bottom_eq,
       ``RSTT.Simplicial.Transfer.diag_eq]),
    (``Finite.right_iff,
      [``Weight.last_iff,
       ``Finite.face12,
       ``Finite.face02,
       ``Finite.at_finish,
       ``RSTT.Simplicial.Transfer.right_eq]),
    (``Finite.sourceIso,
      [``Finite.restriction,
       ``Finite.exponential]),
    (``Finite.edgeIso,
      [``Finite.restriction,
       ``Finite.exponential]),
    (``Finite.firstIso,
      [``Finite.first_square,
       ``Finite.restriction]),
    (``Finite.identity_at,
      [``Finite.read_build,
       ``Finite.natural]),
    (``Finite.source_iff,
      [``Finite.sourceIso,
       ``finite_source]),
    (``Finite.edge_iff,
      [``Groupoidal.cancel,
       ``Groupoidal.edgeAmbient,
       ``Finite.source_edge,
       ``Finite.first_iff,
       ``Finite.edgeIso])]
  for (n, expected) in tests do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      unless (`RSTT).isPrefixOf k do continue
      let some ci := env.find? k | continue
      let some v := ci.value? (allowOpaque := true) | continue
      todo := v.getUsedConstants.toList ++ todo
    for d in expected do
      unless seen.contains d do throwError "Proof of {n} no longer uses {d}"
    logInfo m!"Checked {expected.length} dependencies of {n}."
