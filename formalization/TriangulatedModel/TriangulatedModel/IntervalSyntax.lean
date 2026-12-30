import TriangulatedModel.RussellUa
import TriangulatedSyntax.Shapes

/-! # The order and triangle expressions in the Russell graph -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace A2
variable (X : Cubes.{u})

abbrev triangleCondition := Le (right X) (left X)
abbrev slice := (I (first X)).sigma (triangleCondition X)
abbrev triangle := (I X).sigma (slice X)

theorem bounded (X : Cubes.{u+1}) : (triangle X).d.Bounded :=
  small.sigma (small.sigma small.identity)

variable {X}
theorem applied (op : (opType X).Value) (i j : X ⟶ interval) :
    let B := I (first X)
    let C := I (second X)
    let f := (I X).graph (value i)
    let v : (B.pull f).Value := ⟨j,terminalIsTerminal.hom_ext _ _⟩
    ((B.pull f).app (C.pull (B.lift f)) (B.change C ((I X).body _ op) f) v).val =
      apply op i j := by
  intro B C f v
  rw [Family.app,Family.body_change]
  let w := value ((I X).projection ≫ j)
  have e : (B.pull f).graph v ≫ B.lift f = f ≫ B.graph w := by
    apply B.square.hom_ext
    · rw [Category.assoc,Family.lift_coord,Family.graph_coord,Category.assoc,Family.graph_coord]
      exact ((I X).graph_projection_assoc (value i) j).symm
    · rw [Category.assoc,Family.lift_projection,Family.graph_projection_assoc,Category.assoc,
        Family.graph_projection,Category.comp_id]
  change (B.pull f).graph v ≫ B.lift f ≫ _ = f ≫ B.graph w ≫ _
  rw [← Category.assoc,e,Category.assoc]

end A2
namespace Russell
open A2
open FlatParameters (Env)
open TT (Expr)
variable {g : Env} {X : Cubes.{u+1}} {G : Scope.Frame g X}
    {a b f : Expr}

abbrev rawI := Expr.basic .interval

theorem Elab.binary {i j : X ⟶ TinyInterval.Derived.interval} {op : (opType X).Value}
    (h : Elab (.tm G f (rawI.fn (rawI.fn rawI)) (opType X) op))
    (r : Elab (.tm G a rawI (I X) (A2.value i)))
    (s : Elab (.tm G b rawI (I X) (A2.value j))) :
    Elab (.tm G (.two .app (.two .app f a) b) rawI (I X) (A2.value (A2.apply op i j))) := by
  let B := I (first X)
  let C := I (second X)
  let k := (I X).graph (A2.value i)
  let v : (B.pull k).Value := ⟨j,terminalIsTerminal.hom_ext _ _⟩
  have h₁ : Elab (.tm G (.two .app f a) (rawI.fn rawI)
      ((B.pull k).pi (C.pull (B.lift k))) (B.change C ((I X).body _ op) k)) :=
    Elab.same (Elab.app (b := rawI.fn rawI) (A := I X) (B := B.pi C) h r) rfl
  have h₂ : Elab (.tm G b rawI (B.pull k) v) := Elab.same s rfl
  exact Elab.same (Elab.app (b := rawI) (A := B.pull k) (B := C.pull (B.lift k)) h₁ h₂)
    (A2.applied op i j)

theorem Elab.meet {i j : X ⟶ TinyInterval.Derived.interval} (r : Elab (.tm G a rawI (I X) (A2.value i)))
    (s : Elab (.tm G b rawI (I X) (A2.value j))) :
    Elab (.tm G (.two .app (.two .app (.basic .meet) a) b) rawI (I X) (A2.value (A2.meet i j))) :=
  Elab.same (Elab.binary (op := infimum X) (Elab.basic .meet trivial) r s) (meet_beta i j)

theorem Elab.join {i j : X ⟶ TinyInterval.Derived.interval} (r : Elab (.tm G a rawI (I X) (A2.value i)))
    (s : Elab (.tm G b rawI (I X) (A2.value j))) :
    Elab (.tm G (.two .app (.two .app (.basic .join) a) b) rawI (I X) (A2.value (A2.join i j))) :=
  Elab.same (Elab.binary (op := supremum X) (Elab.basic .join trivial) r s) (join_beta i j)

theorem Elab.order {i j : X ⟶ TinyInterval.Derived.interval} (r : Elab (.tm G a rawI (I X) (A2.value i)))
    (s : Elab (.tm G b rawI (I X) (A2.value j))) :
    Elab (.ty G (.two .ident (.two .app (.two .app (.basic .meet) a) b) a)
      (Le i j) small.identity) :=
  Elab.interval.ident (r.meet s) r

abbrev axes (G : Scope.Frame g X) : Scope.Frame ((g.bind rawI).bind rawI) (second X) :=
  (G.snoc .plain .one (I X)).snoc .plain .one (I (first X))

theorem Elab.axisLeft (G : Scope.Frame g X) :
    Elab (.tm (g := (g.bind rawI).bind rawI) (axes G) (.var 1) rawI (I _) (A2.value (left X))) := by
  let e : (g.bind rawI).Entry 0 .plain rawI := Env.entry_zero.mpr ⟨rfl,LICS.Mode.refl _⟩
  let e' : ((g.bind rawI).bind rawI).Entry 1 .plain rawI := Env.entry_succ.mpr ⟨_,e,rfl⟩
  let H : Scope.Frame (g.bind rawI) (first X) := G.snoc .plain .one (I X)
  have h : Scope.Frame.atEntry (axes G) e' =
      (Scope.Frame.atEntry H e).pull (I (first X)).projection := rfl
  rw [show Scope.Frame.atEntry H e = ⟨axis,(I X).coord⟩ from last G rawI _ _] at h
  exact Elab.read e' h

theorem Elab.axisRight (G : Scope.Frame g X) :
    Elab (.tm (g := (g.bind rawI).bind rawI) (axes G) (.var 0) rawI (I _) (A2.value (right X))) :=
  Elab.read (Env.entry_zero.mpr ⟨rfl,LICS.Mode.refl _⟩)
    (last (g := g.bind rawI) (G.snoc .plain .one (I X)) rawI (I (first X)) _)

theorem Elab.simplex (G : Scope.Frame g X) :
    Elab (.ty G (TT.simplex 0) (triangle X) (bounded X)) :=
  Elab.sigma Elab.interval (Elab.sigma Elab.interval
    ((Elab.axisRight G).order (Elab.axisLeft G)))

end Russell
end RSTT.Triangulated.Context
