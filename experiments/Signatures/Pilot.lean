import Foundation.RSTT.Ordinary.Specialization
import Foundation.Semantics.Descent.Assignment
import Foundation.RSTT.Simplicial.Segal.Characterization
import Foundation.RSTT.Simplicial

/-! Mixed arity and nested declarations over the interval theory. -/
namespace RSTT.Simplicial.SignatureTest
open Ordinary

def root : Arity sig := ⟨0,0,CubeCtx.empty,[],.nil⟩
def X : Ty sig n m := .symbol 0 (p := 0) (q := 0) Fin.elim0 Fin.elim0
def Z : Ty sig n m := .symbol 1 (p := 0) (q := 0) Fin.elim0 Fin.elim0
def Y (x : Tm sig n m) : Ty sig n m := .symbol 2 (p := 0) (q := 1) Fin.elim0 (fun _ => x)
def family : Arity sig := ⟨0,1,CubeCtx.empty,[],Ctx.nil.snoc X⟩
abbrev second : Arity sig :=
  ⟨1,2,CubeCtx.single interval,[.eq (.var 0) zero],(Ctx.nil.snoc X).snoc (Y (.var 0))⟩

abbrev first := theory.bare.append [root]
abbrev two := first.append [root]
abbrev three := two.append [family]
abbrev four := three.append [second]

variable {L : Language sig} {n m} {B : Base L n} {Γ : Ctx sig n m}

def fromEmpty (w : WFContext B Γ) :
    BaseMap (arityBase L root) B (fun i => Fin.elim0 i) :=
  ⟨fun i => Fin.elim0 i,w.wf,fun _ h => nomatch h⟩

def xForm (e : L.entries[0]? = some root) (w : WFContext B Γ) : IsType B Γ X :=
  .symbolF e w (fromEmpty w) (fun i => Fin.elim0 i)

theorem emptyEq {α : Sort u} (f : Fin 0 → α) : f = Fin.elim0 := funext fun i => Fin.elim0 i

def yForm (e : L.entries[2]? = some family) {x} (d : HasType B Γ x X) :
    IsType B Γ (Y x) := by
  refine .symbolF e d.regular.ctx (fromEmpty d.regular.ctx) (fun j => ?_)
  cases j using Fin.cases with
  | zero =>
    simpa [inputType, family, Ctx.lookup, X, Ty.ps, Ty.sub,
      emptyEq] using d
  | succ k => exact Fin.elim0 k

def valid : four.Valid := by
  have r : first.Valid := .snoc (.bare theory) (.nil WF.nil)
  have s : two.Valid := .snoc r (.nil WF.nil)
  have t : three.Valid := .snoc s (.snoc (.nil WF.nil) (xForm rfl (.nil WF.nil)))
  let w : WFContext (arityBase three second) .nil :=
    .nil (.single (.eq (Typed.var (0 : Fin 1)) typedZero))
  let u := Derivation.snoc w (xForm rfl w)
  refine .snoc t (.snoc u (yForm rfl ?_))
  simpa [Ctx.lookup,X,Ty.sub,emptyEq] using Derivation.var u 0

def genericFourth := generic (D := second) (i := 3) valid rfl

def zForm (w : WFContext (T := four) B' Γ) : IsType B' Γ Z :=
  .symbolF (D := root) rfl w (fromEmpty w) (fun i => Fin.elim0 i)

/-- Both directions of §5.5 at X, prior to choosing any semantic display. -/
def comparison55 := Segal.theorem55
  (xForm (L := first) (B := arityBase first root) rfl (.nil WF.nil))

#print axioms comparison55
#print axioms Replacement.specialize
#print axioms Replacement.retract
#print axioms Descent.Coordinates.Coherent.symbol
#print axioms Descent.Coordinates.Basic.unique_assignment
#print axioms valid
#print axioms genericFourth
#print axioms Derivation.reindex
#print axioms Derivation.regular
#print axioms Derivation.compareWith
#print axioms Derivation.natural
#print axioms Derivation.append
end RSTT.Simplicial.SignatureTest
