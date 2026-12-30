import Comparison521
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT RSTT.Ordinary RSTT.Simplicial RSTT.Simplicial.Segal
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double RSTT.Simplicial.Families
universe u w
variable {X : Double.{u}} {W : Double.{w}} {k : Split.Side} {b : Sound.Boundary k W X}

open Comparison521

example (t : Sound.small k b) : Geometric.down (toGeometric (Sound.up t)) = t := by
  rw [Comparison521.up, Geometric.down_up]

example (t : Geometric.small k b) : Sound.down (toSound (Geometric.up t)) = t :=
  Comparison521.mixed t

#print axioms Comparison521.up
#print axioms Comparison521.down
#print axioms Comparison521.mixed
#print axioms Comparison521.nerve
#print axioms Comparison521.post
#print axioms Comparison521.postDirected
#print axioms Comparison521.raw

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.Transfer.Comparison521).isPrefixOf n then acc.push n else acc)
    (#[] : Array Name)
  for n in [``Comparison521.nerve, ``Comparison521.mixed,
      ``Comparison521.post, ``Comparison521.postDirected, ``Comparison521.raw] do
    unless names.contains n do throwError "Missing declaration {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} declarations in the comparison."
