import LICSModes
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.LICS

#print axioms Mode.Presentation.mul
#print axioms Mode.Presentation.cell
#print axioms Derives.sub
#print axioms Derives.regular
#print axioms Morph.ok
#print axioms box_comp
#print axioms box_identity
#print axioms boxedApp_beta
#print axioms available
#print axioms Finite.sound
#print axioms Finite.morphism
#print axioms Finite.noFalsePath

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.LICS).isPrefixOf (privateToUserName n)
    then acc.push n else acc) (#[] : Array Name)
  for n in [``Mode.Presentation.mul, ``Mode.Presentation.cell, ``Derives.ren,
      ``Derives.sub, ``Derives.regular, ``Morph.ok, ``Morph.keyHorizontal,
      ``Dense.modal, ``box_comp, ``box_identity, ``along_beta, ``boxedApp_beta,
      ``available, ``ordinary_blocked, ``Finite.sound, ``Finite.sound_eq,
      ``Finite.morphism, ``Finite.noFalsePath] do
    unless names.contains n do throwError "Missing {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in LICSModes."
