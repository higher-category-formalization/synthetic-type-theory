import ReedyModel.Parameter.Arrows
import ParameterTransfer.Open

/-!
# The left classifier from the two local boundary computations

The telescope uses only weakening, the newest variable and the Π, Σ,
identity operations of the common profile. The additional assumptions
concern a single edge and a single triangle, in arbitrary contexts.
-/
namespace RSTT.Simplicial.Split.Parameter.Open.Formula
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces OpenOrdinary
open Pasting
universe u
noncomputable section

variable {E W : Double.{u}} {n m : Nat} (h : IsReedyFibrant (obj E))
  (P : Profile.{u} (language n))

def vertex (e : P.Env m W) (a : Ty sig n m) (t : Tm sig n m) (x : Hom W E) : Prop :=
  P.tm e a t (objType h W) ⟨x,rfl⟩

def lineDisplay : Display admissible.{u} :=
  ⟨_,_,Extension.display endsIn (Split.forget E),
    shape_fibration endIn _ (Restriction.constant_fib h)⟩

/-- A typed edge with its observed line. Retain the split display, but
allow its name to be a reindexed name from a preceding binder. -/
def edge (e : P.Env m W) (a : Ty sig n m) (x y t : Tm sig n m)
    (f : Pasting.Path W E) : Prop :=
  ∃ (b : Hom W (lineDisplay h).V) (s : Sec (lineDisplay h).p b),
    P.tm e (OpenSegal.hom a x y) t ⟨lineDisplay h,b⟩ s ∧ uncurry s.map = f

structure Boundaries : Prop where
  line : ∀ {m W} {e : P.Env m W} {a : Ty sig n m} {x y X Y},
    P.ty e a (objType h W) → vertex h P e a x X → vertex h P e a y Y →
    P.ty e (OpenSegal.hom a x y) (Edge.type h X Y)
  triangle : ∀ {m W} {e : P.Env m W} {a : Ty sig n m} {x y z f g t}
    (s : Spine W E) (d : Pasting.Path W E) (l : src d = src s.f) (r : tgt d = tgt s.g),
    P.ty e a (objType h W) → edge h P e a x y f s.f → edge h P e a y z g s.g →
    edge h P e a x z t d →
    P.ty e (OpenSegal.hom₂ a f g t) (ext h Segal.rimIn (s.frame d l r))

variable {h P} {e : P.Env m W} {a b : Ty sig n m} {x y t : Tm sig n m}
  {X Y : Hom W E} {A : TypeOver W} {f : Pasting.Path W E}
  (k : P.Laws)

include k in
theorem vertex_old (l : P.ty e b A) (u : vertex h P e a t X) :
    vertex h P (P.extend l) (a.sub TSub.shift) (t.sub TSub.shift) (X.comp A.projection) :=
  k.older l u

include k in
theorem vertex_new (l : P.ty e a (objType h W)) :
    vertex h P (P.extend l) (a.sub TSub.shift) (.var 0) (element h W) := k.newest l

include k in
theorem edge_new (l : P.ty e (OpenSegal.hom a x y) (Edge.type h X Y)) :
    edge h P (P.extend l) (a.sub TSub.shift) (x.sub TSub.shift) (y.sub TSub.shift)
      (.var 0) (Edge.read h X Y (.id _)) := by
  unfold edge
  rw [← OpenSegal.hom_sub]
  exact ⟨_,fresh (Edge.type h X Y),k.newest l,rfl⟩

include k in
theorem edge_old (l : P.ty e b A) (u : edge h P e a x y t f) :
    edge h P (P.extend l) (a.sub TSub.shift) (x.sub TSub.shift) (y.sub TSub.shift)
      (t.sub TSub.shift) (f.comp (over A.projection Line)) := by
  obtain ⟨z,s,v,rfl⟩ := u
  unfold edge
  rw [← OpenSegal.hom_sub]
  exact ⟨_,s.pull A.projection,k.older l v,rfl⟩

variable (H : Boundaries h P)

set_option maxHeartbeats 650000 in
include k H in
theorem read {e : P.Env m terminal.{u}} (l : P.ty e a (constant h)) :
    P.ty e (OpenSegal.isSegal a) (isSegal h) := by
  let v := k.weaken l l
  let w := k.weaken v v
  let t := k.weaken w w
  let x := vertex_old k w (vertex_old k v (vertex_new k (h := h) l))
  let y := vertex_old k w (vertex_new k (h := h) v)
  let z := vertex_new k (h := h) w
  let p := H.line t x y
  let r := k.weaken p t
  let q := H.line r (vertex_old k p y) (vertex_old k p z)
  let m := k.weaken q r
  let j := H.line m (vertex_old k q (vertex_old k p x)) (vertex_old k q (vertex_old k p z))
  let b := H.triangle (TriangleData.sides h) (TriangleData.diagonal h)
    (TriangleData.fromSource h) (TriangleData.toTarget h) (k.weaken j m)
    (edge_old k j (edge_old k q (edge_new k (h := h) p)))
    (edge_old k j (edge_new k (h := h) q)) (edge_new k (h := h) j)
  exact k.pi l (k.pi v (k.pi w (k.pi p (k.pi q (k.contract (k.sigma j b))))))

end
end RSTT.Simplicial.Split.Parameter.Open.Formula
