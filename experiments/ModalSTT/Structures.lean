import ModalUniverses.Structured

/-! Clients of the public structure homomorphism theorem. -/

namespace StructureExamples

open RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open Families Split DirectedUniverse DirectedUniverse.Inverse
open DirectedUniverse.Modal.Resolved World.CodesModel World.CodesModel.Structured

universe u v w
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {G : World.{u+1}} {a b : Hom G.obj Spaces.{u}} {P : Double.{w}}

def two (c x : Sec pointed a) : Bool → Sec pointed a
  | false => c
  | true => x

-- The two projections on a pointed space are the constant and the identity.
example (p : Hom G.obj P) (c x : Sec pointed a) :
    applyOp (Structured.projection P false) p (two (G := G) c x) = c := rfl

example (p : Hom G.obj P) (c x : Sec pointed a) :
    applyOp (Structured.projection P true) p (two (G := G) c x) = x := rfl

/-- Any uniform unary operation on pointed spaces preserves the point. -/
example (t : Structured.Operation.{u} Bool P) (p : Hom G.obj P) (c : Sec pointed a) :
    Nonempty (TypeOver.identity (space G a) (applyOp t p (two (G := G) c c)) c).Value := by
  have e : two (G := G) c c = fun _ => c := by funext i; cases i <;> rfl
  rw [e]
  exact Structured.diagonal (G := G) t p c

/-- The base point need only be preserved by a path. The second point is
an arbitrary argument, evaluated at its actual image. -/
example (t : Structured.Operation.{u} Bool P) (p : Hom G.obj P)
    (k : Hom (total a) (total b)) (hk : (Inverse.proj b).comp k = Inverse.proj a)
    (c x : Sec pointed a) (d : Sec pointed b)
    (e : Nonempty (TypeOver.identity (space G b) (send k hk c) d).Value) :
    Nonempty (TypeOver.identity (space G b)
      (applyOp t p (two (G := G) d (send k hk x)))
      (send k hk (applyOp t p (two (G := G) c x)))).Value := by
  apply preserves (G := G) t p k hk (two (G := G) c x) (two (G := G) d (send k hk x))
  intro i
  cases i
  · exact e
  · exact ⟨G.reflexivity (space G b) (send k hk x)⟩

section Syntax

open RSTT.ModalSTT RSTT.ModalSTT.Directed
variable {th : ModalTheory} {g : Raw} {D : Scope th g} {ρ : Nat → World.Value.{u+1}}
    {s t : Code D}

/-- Apply a family of raw unary programs to the input. A single
semantic operation on the tuple then commutes with the interpreted map.
The point preservation proofs come from the directed rules. -/
example {ι : Type v} (r : Reading ρ D G) (op : Structured.Operation.{u} ι P)
    (p : Hom G.obj P) (k : Directed.Map s t) (x : Pt s) (ops : ι → Directed.Operation th) :
    Nonempty (TypeOver.identity (r.decoded t)
      (applyOp op p (fun i => r.point ((ops i).apply (k.app x))))
      ((r.field k).pull (Split.graph
        (applyOp op p (fun i => r.point ((ops i).apply x)))))).Value := by
  apply Structured.application r op p k (fun i => (ops i).apply x)
    (fun i => (ops i).apply (k.app x))
  intro i
  exact .unique (.realize k ((ops i).apply x)) (.map (ops i) (.realize k x))

end Syntax
end
end StructureExamples
