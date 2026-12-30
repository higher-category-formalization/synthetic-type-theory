import TriangulatedModel.SimplexTest
import FlatParameters.ClippedRaw

/-!
# The very same descending simplex in syntax and the cubical model

Use the Russell graph inside any annotated scope. The recursive
call sees the new upper bound, and the final comparison sees
both interval variables under the binder for the tail.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Context.A2.Clipped
open RSTT.Triangulated.Simplicial


open Russell
open Scope
open TT (Expr)
open FlatParameters (Env)
variable {X : Cubes.{u+1}} {g : Env} (G : Frame g X)

abbrev here : Frame (g.bind rawI) (first X) := G.snoc .plain .one (I X)
abbrev atTail (c : Expr) (A : Family (first X)) :
    Frame ((g.bind rawI).bind c) A.total := (here G).snoc .plain .one A

def BoundAt (t : Expr) (b : X ⟶ interval) :=
  ∀ c A, Elab (.tm (g := (g.bind rawI).bind c) (atTail G c A)
    ((t.wk 0).wk 0) rawI (I _) (A2.value (A.projection ≫ (I X).projection ≫ b)))

theorem upper : BoundAt G (.basic .hi) (hi X) :=
  fun _ _ => Elab.basic .hi trivial

theorem previous : BoundAt (here G) (.var 0) (topVar X) := by
  intro c A
  let e : (g.bind rawI).Entry 0 .plain rawI := Env.entry_zero.mpr ⟨rfl,LICS.Mode.refl _⟩
  let e' : ((g.bind rawI).bind rawI).Entry 1 .plain rawI := Env.entry_succ.mpr ⟨_,e,rfl⟩
  let e'' : (((g.bind rawI).bind rawI).bind c).Entry 2 .plain rawI :=
    Env.entry_succ.mpr ⟨_,e',rfl⟩
  have h : Frame.atEntry (atTail (here G) c A) e'' =
      ((Frame.atEntry (here G) e).pull (I (first X)).projection).pull A.projection := rfl
  rw [show Frame.atEntry (here G) e = ⟨axis,(I X).coord⟩ from last G rawI _ _] at h
  exact Elab.read e'' h

theorem current (c : Expr) (A : Family (first X)) :
    Elab (.tm (g := (g.bind rawI).bind c) (atTail G c A)
      (.var 1) rawI (I _) (A2.value (A.projection ≫ topVar X))) := by
  let e : (g.bind rawI).Entry 0 .plain rawI := Env.entry_zero.mpr ⟨rfl,LICS.Mode.refl _⟩
  let e' : ((g.bind rawI).bind c).Entry 1 .plain rawI := Env.entry_succ.mpr ⟨_,e,rfl⟩
  have h : Frame.atEntry (atTail G c A) e' = (Frame.atEntry (here G) e).pull A.projection := rfl
  rw [show Frame.atEntry (here G) e = ⟨axis,(I X).coord⟩ from last G rawI _ _] at h
  exact Elab.read e' h

theorem interpret (n : ℕ) (t : Expr) (b : X ⟶ interval) (h : BoundAt G t b) :
    Elab (.ty G (FlatParameters.Probes.Clipped.sectionType n t) (bounded n b) (small n b)) := by
  induction n generalizing X g t with
  | zero => exact Elab.interval.ident (Elab.basic .lo trivial) (Elab.basic .lo trivial)
  | succ n ih =>
    let c := FlatParameters.Probes.Clipped.sectionType n (.var 0)
    let A := bounded n (topVar X)
    exact Elab.sigma Elab.interval (Elab.sigma
      (ih (here G) (.var 0) (topVar X) (previous G))
      ((current G c A).order (h c A)))

theorem shape_elab (n : ℕ) :
    Elab (.ty G (FlatParameters.Probes.Clipped.shape n) (shape n X) (small n (hi X))) :=
  interpret G n _ _ (upper G)

abbrev named (n : ℕ) (X : Cubes.{u+1}) := (shape n X).classify (small n (hi X))

theorem named_elab (n : ℕ) :
    Elab (.tm G (FlatParameters.Probes.Clipped.shape n) (.univ 0)
      (universeType X) (named n X)) :=
  (shape_elab G n).name

abbrev domain (n : ℕ) := (decode (named n (⊤_ Cubes.{u+1}))).total

def decodedIso (n : ℕ) : domain.{u} n ≅ Flat.simplex n :=
  ((shape n _).comparison (small _ _)).symm ≪≫ identify n

local instance hom_fibrant (K : Cubes.{u+1}) [IsFibrant X] :
    IsFibrant ((ihom K).obj X) := preserve_fibrant (Simplicial.hom_quillen K) X

open StrictFlat.World
variable [IsFibrant X] (R : Resolution X)

def codeTest (n : ℕ) :=
  let _ := R.fibrant
  Closed.Passed ((ihom (domain n)).map R.unit)

theorem decoded_test (n : ℕ) : codeTest R n := by
  have := R.fibrant
  exact (Closed.criterion ((ihom (domain n)).map R.unit)).mpr
    (Simplicial.iso_weak R.unit (decodedIso n).symm (simplex_maps R n))

theorem joint (n : ℕ) :
    Elab (.tm (g := Env.empty) Scope.empty (FlatParameters.Probes.Clipped.shape n)
      (.univ 0) (universeType (⊤_ Cubes.{u+1})) (named n _)) ∧ codeTest R n :=
  ⟨named_elab (g := Env.empty) Scope.empty n,decoded_test R n⟩

end Context.A2.Clipped
end RSTT.Triangulated
