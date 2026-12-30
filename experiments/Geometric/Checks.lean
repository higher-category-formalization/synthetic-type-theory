import Geometric
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Geometric
open Double Families
universe u v w r s t

noncomputable example (X : Double.{u}) (s : Inverse (interpreted X)) :
    Inverse (restrict (embed (hornInSimplex 3 1)) X) :=
  fromInterpreted 1 (by decide) (by decide) s

example (C : Cat.{u,v}) (W : Double.{w}) (h : Hom W (Double.power (geo (horn 3 2)) C.object)) :
    Diagrams.Fill (embed (hornInSimplex 3 2)) h :=
  nerveFill C 2 (by decide) (by decide) h

example (C : Cat.{u,v}) (D : Cat.{w,r}) (F : Hom C.object D.object)
    (f g : C.Mor) (h : C.tgt f = C.src g) :
    Nerves.mapMor F (C.seq f g) = D.seq (Nerves.mapMor F f) (Nerves.mapMor F g) :=
  Nerves.map_seq F f g h

example (C : Cat.{u,v}) (D : Cat.{w,r}) (F : Nerves.Functor C D) :
    Inverse (Extension.display (embed (hornInSimplex 5 4)) F.onNerve) :=
  Relative.onFunctor 4 (by decide) (by decide) F

example (C : Cat.{u,v}) (D : Cat.{w,r}) (F G : Hom C.object D.object)
    (a : Directed.InPower F G) (f : C.Mor) :
    D.seq (Nerves.mapMor F f) ((Nerves.transfer a).app (C.tgt f)) =
      D.seq ((Nerves.transfer a).app (C.src f)) (Nerves.mapMor G f) :=
  (Nerves.transfer a).natural f

example {A : Cat.{u,v}} {B : Cat.{w,r}} {C : Cat.{s,t}}
    {F G : Hom A.object B.object} {J K : Hom B.object C.object}
    (β : Directed J K) (α : Directed F G) :
    Nerves.vcomp (α.post J) (β.pre G) = Nerves.vcomp (β.pre F) (α.post K) :=
  Gray.interchange β α C.rs55Inverse

#print axioms coord_pull
#print axioms raise
#print axioms Geometric.lower
#print axioms actual
#print axioms cut_spec
#print axioms diagonal_spec
#print axioms cut_unique
#print axioms diagonal_unique
#print axioms rimCut_unique
#print axioms rimDiagonal_unique
#print axioms Retract.down_up
#print axioms Retract.down_reindex
#print axioms down_up
#print axioms walls
#print axioms Retract.inverse
#print axioms Product.inverse
#print axioms fromInterpreted
#print axioms nerveFill
#print axioms nerveUnique
#print axioms tetrahedron_at
#print axioms tetrahedron_up
#print axioms postAll
#print axioms postTriangle
#print axioms Nerves.map_seq
#print axioms Nerves.recover
#print axioms Nerves.recognize
#print axioms Relative.onFunctor
#print axioms Relative.natural
#print axioms Components.beta
#print axioms Components.eta
#print axioms Components.natural
#print axioms Components.powerInverse
#print axioms Directed.post_term
#print axioms Directed.pre_term
#print axioms Directed.ofTerm_term
#print axioms Directed.term_ofTerm
#print axioms Nerves.natural
#print axioms Nerves.component_ext
#print axioms Nerves.transfer_realize
#print axioms Nerves.realize_transfer
#print axioms Vertical.natural
#print axioms Nerves.component_vcomp
#print axioms Nerves.horizontal_at
#print axioms Gray.first_triangle
#print axioms Gray.second_triangle
#print axioms Gray.interchange
#print axioms Nerves.interchange

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.Transfer.Geometric).isPrefixOf (privateToUserName n) then acc.push n else acc)
    (#[] : Array Name)
  for n in [``actual, ``cut_spec, ``diagonal_spec, ``Retract.down_up, ``down_up,
      ``Product.inverse, ``fromInterpreted, ``tetrahedron_at, ``Nerves.map_seq,
      ``Nerves.recover, ``Relative.onFunctor, ``Components.eta, ``Nerves.transfer_realize,
      ``Nerves.realize_transfer, ``Nerves.component_vcomp, ``Gray.interchange, ``Nerves.interchange] do
    unless names.contains n do throwError "Missing declaration {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} geometric transfer declarations."
