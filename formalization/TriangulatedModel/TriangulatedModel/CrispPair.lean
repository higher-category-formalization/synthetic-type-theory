import TriangulatedModel.RussellA8
import TriangulatedModel.RussellVariables

/-!
# Two independent type variables under a flat lock

The frame reads the older variable at index one through both the
newer variable and the flat lock. This instantiates the interpretation
of the tiny axiom in the open context of two small types.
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


namespace Context.Russell.CrispPair
open Scope FlatParameters
variable {g : Env} {X : Cubes.{u+1}} (G : Frame g X)

abbrev next (g : Env) := g.snoc .flat (.univ 0)
abbrev two (g : Env) := next (next g)
abbrev extend (X : Cubes.{u+1}) := Locked.total .flat (universeType (shapeLock.obj X))
abbrev base (X : Cubes.{u+1}) := extend (extend X)

abbrev add : Frame (next g) (extend X) :=
  G.snoc .flat .one (universeType (shapeLock.obj X))
abbrev frame : Frame (two g) (base X) := add (add G)

theorem context (h : Elab (.ctx G)) : Elab (.ctx (g := two g) (frame G)) :=
  Elab.typeVar .flat (Elab.typeVar .flat h)

theorem first : ((two g).lock .flat).Entry 1 .plain (.univ 0) :=
  Env.entry_lock.mpr (Env.entry_succ.mpr ⟨.univ 0, Env.entry_zero.mpr
    ⟨rfl,LICS.Mode.refl _⟩,rfl⟩)

theorem second : ((two g).lock .flat).Entry 0 .plain (.univ 0) :=
  Env.entry_lock.mpr (Env.entry_zero.mpr ⟨rfl,LICS.Mode.refl _⟩)

abbrev source : (universeType (shapeLock.obj (base X))).Value :=
  code (Frame.atEntry (g := (two g).lock .flat) (X := shapeLock.obj (base X)) ((frame G).locked .flat) first).point

abbrev target : (universeType (shapeLock.obj (base X))).Value :=
  code (Frame.atEntry (g := (two g).lock .flat) (X := shapeLock.obj (base X)) ((frame G).locked .flat) second).point

theorem left : Elab (.tm (g := (two g).lock .flat) ((frame G).locked .flat)
    (.var 1) (.univ 0) (universeType _) (source G)) := Elab.read first rfl

theorem right : Elab (.tm (g := (two g).lock .flat) ((frame G).locked .flat)
    (.var 0) (.univ 0) (universeType _) (target G)) := Elab.read second rfl

theorem represented :
    Elab (.ty (g := two g) (frame G) (.one .repr (.var 1)) (A8.repr (source G)) A8.small) :=
  (left G).reprT

theorem comparison :
    Elab (.tm (g := two g) (frame G) (FlatParameters.action (.var 1) (.var 0))
      (TT.Expr.fn (FlatParameters.source (.var 1) (.var 0)) (FlatParameters.target (.var 1) (.var 0)))
      (arrow (A8.sourceBox (source G) (target G)) (A8.targetBox (source G) (target G)))
      (A8.action (source G) (target G))) :=
  (left G).tinyAction (right G)

theorem result :
    Elab (.ty (g := two g) (frame G) (FlatParameters.axiom8 (.var 1) (.var 0))
      (A8.equivalence (source G) (target G)) (A8.small_equivalence _ _)) ∧
    Elab (.tm (g := two g) (frame G) (.two .tiny (.var 1) (.var 0))
      (FlatParameters.axiom8 (.var 1) (.var 0)) (A8.equivalence (source G) (target G))
      (A8.witness (source G) (target G))) ∧
    trivialFibrations _ (A8.equivalence (source G) (target G)).projection :=
  ⟨(left G).tinyType (right G) (comparison G),((left G).tinyProof (right G)).1,A8.contractible _ _⟩

end Context.Russell.CrispPair
end RSTT.Triangulated
