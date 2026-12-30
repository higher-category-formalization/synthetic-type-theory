import SimplicialSound
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT RSTT.Ordinary RSTT.Simplicial RSTT.Simplicial.Transfer
open RSTT.Simplicial.Transfer.Double RSTT.Simplicial.Families
open RSTT.Simplicial.Families.Sound RSTT.Simplicial.Segal

universe u v w r
variable {W : Double.{w}} {V : Double.{v}} {X : Double.{u}} {Y : Double.{r}}
  {k : Split.Side} {b : Sound.Boundary k W X}

example (t : Sound.small k b) : down (up t) = t := Sound.retract t

example (t : Sound.small k b) (e : Hom V W) :
    down (bigPull (up t) e) = Diagrams.pull t e := by
  rw [down_natural,Sound.retract]

example (g : Hom W (Double.power X Y)) (v : Sound.small k b) :
    (Post.fill g (up v)).map = (up (k := k) (b := Post.map g b) (Post.fill g v)).map :=
  Post.up_map g v

example (p : Hom X Y) (a : Hom (prod W (geo (simplex 3))) Y)
    (z : Sec p (a.comp (Families.base W (embed (spine k))))) (t : Extension.Term z) :
    Dependent.lower (k := k) (a := a) (b := z) (Dependent.lift t) = t :=
  Dependent.retract t

example {n m : Nat} {B : Base theory n} {Γ : Ctx sig n m} {A : Ty sig n m}
    {h : Tm sig n m} (c : IsType B Γ A) (d : HasType B Γ h (.diagram k.rim A)) :
    ((reverseChecked c d).program.abstract (hat_diag b)).map.comp
      ((forwardChecked c d).program.abstract (b := b) rfl).map = .id _ :=
  slice_equation c d b

#print axioms Chart.equal
#print axioms Chart.typedTerm
#print axioms Chart.compute
#print axioms action_leaf
#print axioms action_ps
#print axioms Plan.square
#print axioms cut_spec
#print axioms diagonal_spec
#print axioms Program.independent
#print axioms Program.boundary
#print axioms Program.natural
#print axioms Program.subst_beta
#print axioms Program.rebase_beta
#print axioms Fiber.Arrow.eta
#print axioms up_beta
#print axioms up_boundary
#print axioms down_beta
#print axioms Sound.equation
#print axioms slice_equation
#print axioms Program.dependent_natural
#print axioms Program.dependent_pointOn
#print axioms Dependent.retract
#print axioms Post.typed
#print axioms Post.fill_pull
#print axioms Post.endpoint
#print axioms Post.fixed
#print axioms Post.up_map
#print axioms Post.down_map

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.Families.Sound).isPrefixOf n then acc.push n else acc) (#[] : Array Name)
  for n in [``Chart.typedTerm, ``Program.independent, ``cut_spec, ``Sound.equation, ``slice_equation,
      ``Program.dependent_pointOn, ``Dependent.retract, ``Post.up_map] do
    unless names.contains n do throwError "Missing declaration {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} declarations in the simplicial soundness experiment."
