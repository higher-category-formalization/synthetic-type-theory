import TriangulatedModel.PhoaChange

/-! # Interpreting the normal-form and unary-estimate types in the Russell graph -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory

namespace A2.Phoa
namespace Syntax
open TT TT.Form

def arity := arr Form.I Form.I
def atOne (f : Form) := Form.app f Form.hi
def lowSide (f i : Form) := le (TT.infimum (atOne f) i) (Form.app f i)
def highSide (f i : Form) := le (Form.app f i) (atOne f)
def normal := all arity fun f => all Form.I fun i =>
  eq (Form.app f i) (TT.supremum (Form.app f Form.lo) (TT.infimum (atOne f) i))
def unary := all arity fun f => all Form.I fun i =>
  Form.prod (lowSide f i) (highSide f i)
end Syntax

open Russell
open FlatParameters (Env)
open TT (Expr)
variable {X : Cubes.{u+1}} {g : Env} {G : Scope.Frame g X}

abbrev rawFn := rawI.fn rawI
abbrev context (g : Env) := (g.bind rawFn).bind rawI
abbrev frame (G : Scope.Frame g X) : Scope.Frame (context g) (args X) :=
  (G.snoc .plain .one (fn X)).snoc .plain .one (I _)

theorem fnElab : Elab (.ty G rawFn (fn X) (small.pi small)) :=
  Elab.pi Elab.interval Elab.interval

theorem appElab {a b : Expr} {f : (fn X).Value} {i : X ⟶ interval}
    (h : Elab (.tm G a rawFn (fn X) f))
    (w : Elab (.tm G b rawI (I X) (A2.value i))) :
    Elab (.tm G (.two .app a b) rawI (I X) (A2.value (atArg f i))) :=
  Elab.same (Elab.app (b := rawI) (A := I X) (B := I _) h w) rfl

theorem fnEntry (g : Env) : (context g).Entry 1 .plain rawFn :=
  Env.entry_succ.mpr ⟨_,Env.entry_zero.mpr ⟨rfl,LICS.Mode.refl _⟩,rfl⟩

theorem argEntry (g : Env) : (context g).Entry 0 .plain rawI :=
  Env.entry_zero.mpr ⟨rfl,LICS.Mode.refl _⟩

theorem read_fn (G : Scope.Frame g X) :
    Scope.Frame.atEntry (frame G) (fnEntry g) = ⟨(fn (args X)).d,(function X).val⟩ := by
  let e : (g.bind rawFn).Entry 0 .plain rawFn := Env.entry_zero.mpr ⟨rfl,LICS.Mode.refl _⟩
  have h : Scope.Frame.atEntry (frame G) (fnEntry g) =
      (Scope.Frame.atEntry (g := g.bind rawFn) (G.snoc .plain .one (fn X)) e).pull
        (I (domain X)).projection := rfl
  rw [show Scope.Frame.atEntry (g := g.bind rawFn) (G.snoc .plain .one (fn X)) e =
    ⟨(fn X).d,(fn X).coord⟩ from Russell.last G rawFn (fn X) e] at h
  exact h

theorem read_arg (G : Scope.Frame g X) :
    Scope.Frame.atEntry (frame G) (argEntry g) = ⟨axis,argument X⟩ :=
  Russell.last (g := g.bind rawFn) (G.snoc .plain .one (fn X)) rawI (I (domain X)) _

theorem fnVar (G : Scope.Frame g X) :
    Elab (.tm (g := context g) (frame G) (.var 1) rawFn (fn (args X)) (function X)) :=
  Elab.read (fnEntry g) (read_fn G)

theorem argVar (G : Scope.Frame g X) :
    Elab (.tm (g := context g) (frame G) (.var 0) rawI (I (args X)) (A2.value (argument X))) :=
  Elab.read (argEntry g) (read_arg G)

theorem normalElab (G : Scope.Frame g X) :
    Elab (.ty G (Syntax.normal 0) (normalType X) ((small.pi small).pi (small.pi small.identity))) :=
  fnElab.pi (Elab.interval.pi (Elab.interval.ident
    (appElab (fnVar G) (argVar G))
    ((appElab (i := lo _) (fnVar G) (Elab.basic .lo trivial)).join
      ((appElab (i := hi _) (fnVar G) (Elab.basic .hi trivial)).meet (argVar G)))))

abbrev rawLow := Syntax.lowSide (TT.Form.free 0) (TT.Form.free 1) 2
abbrev rawHigh := Syntax.highSide (TT.Form.free 0) (TT.Form.free 1) 3
abbrev domainLow (X : Cubes.{u+1}) := low (function X) (argument X)

theorem lowElab (G : Scope.Frame g X) :
    Elab (.ty (g := context g) (frame G) rawLow (domainLow X) small.identity) :=
  ((appElab (i := hi _) (fnVar G) (Elab.basic .hi trivial)).meet (argVar G)).order
    (appElab (fnVar G) (argVar G))

theorem highElab (G : Scope.Frame g X) :
    Elab (.ty (g := (context g).bind rawLow) ((frame G).snoc .plain .one (domainLow X))
      rawHigh ((high (function X) (argument X)).pull (domainLow X).projection) small.identity) := by
  let D := domainLow X
  let H : Scope.Frame ((context g).bind rawLow) D.total := (frame G).snoc .plain .one D
  let p := D.projection
  have e : ((context g).bind rawLow).Entry 2 .plain rawFn := Env.entry_succ.mpr ⟨_,fnEntry g,rfl⟩
  have t : ((context g).bind rawLow).Entry 1 .plain rawI := Env.entry_succ.mpr ⟨_,argEntry g,rfl⟩
  have he : Scope.Frame.atEntry H e = (Scope.Frame.atEntry (frame G) (fnEntry g)).pull p := rfl
  have ht : Scope.Frame.atEntry H t = (Scope.Frame.atEntry (frame G) (argEntry g)).pull p := rfl
  rw [read_fn] at he
  rw [read_arg] at ht
  have v := Elab.read (G := H) (A := fn D.total) (v := change (function X) p) e he
  have j := Elab.read (G := H) (A := I D.total) (v := A2.value (p ≫ argument X)) t ht
  have m : Elab (.ty H rawHigh (high (change (function X) p) (p ≫ argument X)) small.identity) :=
    (appElab v j).order (appElab (i := hi _) v (Elab.basic .hi trivial))
  have lift (B : Family D.total) (b : B.d.Bounded)
      (u : B = (high (function X) (argument X)).pull p) (w : Elab (.ty H rawHigh B b)) :
      Elab (.ty H rawHigh ((high (function X) (argument X)).pull p) small.identity) := by
    subst B
    exact w
  exact lift _ _ (upper_pull _ _ _) m

theorem unaryElab (G : Scope.Frame g X) :
    Elab (.ty G (Syntax.unary 0) (unaryType X)
      ((small.pi small).pi (small.pi (small.identity.sigma small.identity)))) :=
  fnElab.pi (Elab.interval.pi ((lowElab G).sigma (highElab G)))

end A2.Phoa
end RSTT.Triangulated.Context
