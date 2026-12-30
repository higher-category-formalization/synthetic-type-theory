import InternalUniverse
import SimplicialModels.Points
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Families RSTT.Simplicial.Families.Universe

universe u v w

-- The actual small arity of RS 5.5 preserves the code level.
noncomputable example :
    Closure (embed horn₂₁InSimplex) generic.{u} generic.{u} :=
  closed _

-- A display can have a large total object and a separately large base.
example {E : Double.{v}} {P : Double.{w}} (p : Hom E P)
    (h : Presentation.{u} p) (t : RectangleTest p) :
    Classification p (Tests.family.{u} walls) :=
  walls.classify h ((walls_iff _).mpr t)

-- A code and a term can be used over a context at any level.
example {W : Double.{w}} {K L : Double.{0}} (i : Hom K L)
    {a : Hom (prod W L) U.{u}} {b : Sec generic (a.comp (base W i))}
    (x : Extension.Body (i := i) (a := a) b) :
    (closed i).openTerm (a := a) (b := b) ((closed i).pack x) = x :=
  Closure.beta (closed i) x

#print axioms classified_iff
#print axioms Presentation.extension
#print axioms Classification.comparison
#print axioms closed
#print axioms Closure.beta
#print axioms Closure.eta
#print axioms Closure.eval_boundary
#print axioms Closure.eval_pull
#print axioms wall_classifier
#print axioms horn_classifier
#print axioms horn_closed

-- Both codes and all tags agree over the original subobject.
#print axioms Align.names
#print axioms Align.tags
#print axioms Tests.codes_lift
#print axioms code_fibrancy
#print axioms unrestricted_walls
#print axioms generic_fails
#print axioms Tests.raiseFamily
#print axioms internal_iff

-- Asking for a type of codes one level higher isolates a geometric problem.
example (e : ∀ m n j, Tests.ExtendsAll.{u} horns (hornMap m n j)) :
    Nonempty (Classification (unique (Tests.codes.{u} horns))
      (Tests.family.{u+1} horns)) :=
  (internal_iff horns).mpr e

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.Families.Universe).isPrefixOf n ||
       (`RSTT.Simplicial.Families.Universe).isPrefixOf (privateToUserName n)
    then acc.push n else acc) (#[] : Array Name)
  for n in [``Presentation.classification, ``classified_iff, ``Classification.comparison,
      ``Presentation.extension, ``closed, ``Closure.code_pull, ``Closure.beta, ``Closure.eta,
      ``Closure.eval_boundary, ``Closure.eval_pull, ``Tests.classified, ``Tests.generic_pass,
      ``wall_generic, ``horn_generic, ``wall_classifier, ``horn_classifier, ``horn_closed,
      ``Align.names, ``Align.tags, ``Tests.codes_lift, ``code_fibrancy, ``code_wall,
      ``unrestricted_horns, ``unrestricted_walls, ``generic_fails, ``empty_outside_fails,
      ``Tests.raiseFamily, ``internal_iff] do
    unless names.contains n do throwError "Missing declaration {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} universe declarations."
