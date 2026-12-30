import ModalUniverses.DiagramLift

/-! Interpret all diagram proof trees. A witness of naturality here
is a homotopy relative to the target code, in the original context. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
open RSTT.Simplicial.Transfer.Geometric RSTT.Simplicial.Families.Covariant
open RSTT.Simplicial.UniverseExtension Inverse
open RSTT.ModalSTT RSTT.ModalSTT.Directed
open Lock Rules OpenCodes.Geometry
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
namespace Diagrams
open RSTT.ModalSTT.Directed.Diagram
universe i j k
variable {I : Type i} {M : I → I → Type j} {V : I → Type k}
    {C W : Double.{u+1}} (l : Hom (prod W intervalObject) C)
    (A : I → Hom C Spaces.{u}) (K : ∀ {a b}, M a b → Field (A a) (A b))
    (X : ∀ {a}, V a → Fiber (A a) l 0)

def denote : ∀ {a t}, Diagram.Term M V a t → Fiber (A a) l t
  | _,_,.var v => X v
  | _,_,.app f x => apply (K f) (face l _) (denote x)
  | a,_,.transport x => push (A a) l (denote x)

theorem follows {a} {x : Diagram.Term M V a 0} {y} (h : Along x y) :
    Follows (A a) l (denote l A K X x) (denote l A K X y) := by
  induction h with
  | @lift a x => exact ⟨travel _ _ _,starts _ _ _,rfl⟩
  | map f _ ih => exact mapped l (K f) ih

theorem transfer {a} {y z : Diagram.Term M V a 1} (h : Diagram.Path y z) :
    Nonempty (Pointed.Relative ((A a).comp (face l 1))
      (denote l A K X y).map (denote l A K X z).map) := by
  cases h with
  | unique p q => exact unique l (follows l A K X p) (follows l A K X q)

theorem naturality {a b : Hom C Spaces.{u}} (f : Field a b) (x : Fiber a l 0) :
    Nonempty (Pointed.Relative (b.comp (face l 1))
      (apply f (face l 1) (push a l x)).map
      (push b l (apply f (face l 0) x)).map) :=
  transfer (I:=Hom C Spaces.{u}) (M:=Field) (V:=fun a => Fiber a l 0)
    l (fun a => a) (fun k => k) (fun v => v) (Diagram.natural (M:=Field) (a:=a) (b:=b)
      (V:=fun c => Fiber c l 0) f (.var x))

/-- The same deduction with open syntax as labels. Only the argument at
the source needs to be supplied, with no extension over C. -/
theorem internal {th : ModalTheory} {g : Raw} {ρ : Nat → Value.{u+1}}
    {G : World.{u+1}} {D : Scope th g} (r : Reading ρ D G)
    (e : Hom (prod W intervalObject) G.obj) {a b : Code D}
    (f : Directed.Map a b) (x : Fiber (r.name a) e 0) :
    Nonempty (TypeOver.identity (space (live W) ((r.name b).comp (face e 1)))
      (apply (r.field f) (face e 1) (push (r.name a) e x))
      (push (r.name b) e (apply (r.field f) (face e 0) x))).Value := by
  obtain ⟨h⟩ := transfer (I:=Code D) (M:=Directed.Map) (V:=fun a => Fiber (r.name a) e 0)
    e r.name (fun k => r.field k) (fun v => v) (Diagram.natural f (.var x))
  exact path_of_deformation _ _ h.toDeformation h.fixed

end Diagrams
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
