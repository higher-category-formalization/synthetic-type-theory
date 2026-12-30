import ModalFin
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open ModalFin

#print axioms Ctx.flatSharp
#print axioms Ctx.shapeFlat
#print axioms Mode.transpose_pull
#print axioms Mode.transpose_post
#print axioms Mode.Cell.interchange
#print axioms Mode.Cell.key_pull
#print axioms Ctx.flatInterval
#print axioms Ctx.flatNull
#print axioms Ctx.bool_null
#print axioms Ctx.nat_null
#print axioms Ctx.Pred.byVertices_iff
#print axioms Ctx.Pred.byVertices_pull
#print axioms Ctx.Pred.full
#print axioms Cat.naive_iff
#print axioms Family.pointsIso
#print axioms Family.Points.initial
#print axioms Family.Points.fromStart_pull
#print axioms Family.mapping
#print axioms Family.mapping_pull
#print axioms Family.fullFaithful
#print axioms Family.essentiallySurjective
#print axioms Family.liftGrid_map
#print axioms Family.cut_roundtrip
#print axioms Family.nerve_roundtrip
#print axioms Examples.fold_allowed
#print axioms Examples.fold_excluded
#print axioms Examples.fold_action
#print axioms Examples.swap_nondegenerate
#print axioms Symmetry.automorphisms
#print axioms Symmetry.act_mul
#print axioms Symmetry.same_arity
#print axioms Symmetry.comparison
#print axioms Symmetry.realize_extract
#print axioms Symmetry.extract_realize
#print axioms Symmetry.view_action
#print axioms Symmetry.loop_nondegenerate
#print axioms Symmetry.loop_mul
#print axioms Symmetry.rightHomotopy_iff
#print axioms Symmetry.fold_in_full
#print axioms Symmetry.no_vertical_fold
#print axioms Symmetry.fold_not_flat

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`ModalFin).isPrefixOf (privateToUserName n) then acc.push n else acc)
    (#[] : Array Name)
  for n in [``Ctx.flatSharp, ``Mode.transpose_pull, ``Mode.Cell.key_pull, ``Ctx.flatNull,
      ``Ctx.Pred.byVertices_iff, ``Ctx.Pred.full, ``Cat.naive_iff, ``Family.pointsIso,
      ``Family.mapping, ``Family.essentiallySurjective, ``Examples.fold_allowed,
      ``Examples.fold_excluded, ``Examples.swap_nondegenerate, ``Symmetry.automorphisms,
      ``Symmetry.comparison, ``Symmetry.realize_extract, ``Symmetry.extract_realize,
      ``Symmetry.loop_nondegenerate, ``Symmetry.rightHomotopy_iff, ``Symmetry.fold_not_flat] do
    unless names.contains n do throwError "Missing {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in ModalFin."
