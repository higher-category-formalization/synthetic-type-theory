import MRsk
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open MRsk
#print axioms check_sound
#print axioms elaborate_sound
#print axioms replay_sound
#print axioms Pinned.generated
#print axioms Pinned.verified
#print axioms Checked.beta

/- Check object-theoretic inputs directly. No external parameter for
postulates, univalence or function extensionality is admitted. -/
open RSTT RSTT.Ordinary RSTT.Simplicial in
example : (Language.mk theory [⟨0, 0, CubeCtx.empty, [], .nil⟩]).Valid := languageValid

open RSTT RSTT.Ordinary RSTT.Simplicial in
example : HasType B (.snoc .nil X) Pinned.program.idTerm (Segal.hom A x x) :=
  Pinned.verified.checked.type_eq ▸ Pinned.verified.checked.typed

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some i =>
      if (`MRsk).isPrefixOf env.header.moduleNames[i.toNat]! then acc.push n
      else acc) (#[] : Array Name)
  unless names.contains ``Pinned.verified do throwError "Missing pinned certificate"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} MRsk declarations."
  -- Only follow values, including opaque proofs. A mention in a type
  -- alone must not satisfy a dependency check.
  let mut seen : NameSet := {}
  let mut todo := [``Pinned.verified]
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    unless (`MRsk).isPrefixOf n do continue
    let some ci := env.find? n | continue
    let some v := ci.value? (allowOpaque := true) | continue
    todo := v.getUsedConstants.toList ++ todo
  let required := [``Pinned.accepted, ``Pinned.generated, ``replay_sound, ``elaborate_sound,
    ``parseChars_sound, ``parse_sound, ``resolve_sound, ``check_sound, ``check, ``certify,
    ``languageValid, ``leftGuard, ``Program.form, ``Program.specialize,
    ``RSTT.Ordinary.Derivation.instantiate, ``RSTT.Ordinary.ExtensionData.intro,
    ``RSTT.Ordinary.ExtensionData.openIntro]
  for k in required do
    unless seen.contains k do throwError "Pinned proof no longer uses {k}"
  logInfo m!"Checked {required.length} certificate dependencies."
