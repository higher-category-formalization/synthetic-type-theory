import TriangulatedModel.PhoaCompare
import TriangulatedModel.PhoaSyntax

/-! # Phoa's endpoint principle in the Russell graph -/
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

def ordered := all arity fun f => le (Form.app f Form.lo) (Form.app f Form.hi)
def atPole (f g i : Form) := eq (Form.app f i) (Form.app g i)
def detect := all arity fun f => all arity fun g =>
  arr (atPole f g Form.lo) (arr (atPole f g Form.hi) (eq f g))
def principle := Form.prod ordered detect
end Syntax

open Russell
open FlatParameters (Env)
open TT (Expr)
variable {X : Cubes.{u+1}} {g : Env} {G : Scope.Frame g X}
    {f h : (fn X).Value} {i j : Nat}

structure Reads (G : Scope.Frame g X) (i : Nat) (f : (fn X).Value) : Prop where
  entry : g.Entry i .plain rawFn
  found : Scope.Frame.atEntry G entry = ⟨(fn X).d,f.val⟩

theorem Reads.term (r : Reads G i f) : Elab (.tm G (.var i) rawFn (fn X) f) :=
  Elab.read r.entry r.found

theorem Reads.last (G : Scope.Frame g X) :
    Reads (g := g.bind rawFn) (G.snoc .plain .one (fn X)) 0 (variableAt X) :=
  ⟨Env.entry_zero.mpr ⟨rfl,LICS.Mode.refl _⟩,Russell.last G rawFn (fn X) _⟩

theorem Reads.snoc (r : Reads G i f) (a : Expr) (A : Family X) :
    Reads (g := g.bind a) (G.snoc .plain .one A) (i+1) (change f A.projection) := by
  refine ⟨Env.entry_succ.mpr ⟨_,r.entry,rfl⟩,?_⟩
  change (Scope.Frame.atEntry G r.entry).pull A.projection = _
  rw [r.found]
  rfl

theorem orderedElab (G : Scope.Frame g X) :
    Elab (.ty G (Syntax.ordered 0) (orderedType X) ((small.pi small).pi small.identity)) :=
  fnElab.pi ((appElab (i := lo _) (Reads.last G).term (Elab.basic .lo trivial)).order
    (appElab (i := hi _) (Reads.last G).term (Elab.basic .hi trivial)))

abbrev rawAt (i j : Nat) (b : TT.Basic) :=
  Expr.two .ident (.two .app (.var i) (.basic b)) (.two .app (.var j) (.basic b))

theorem Reads.low (r : Reads G i f) (s : Reads G j h) :
    Elab (.ty G (rawAt i j .lo) (starts f h) small.identity) :=
  Elab.interval.ident (appElab (i := lo _) r.term (Elab.basic .lo trivial))
    (appElab (i := lo _) s.term (Elab.basic .lo trivial))

theorem Reads.high (r : Reads G i f) (s : Reads G j h) :
    Elab (.ty G (rawAt i j .hi) (pointwise f h (hi _)) small.identity) :=
  Elab.interval.ident (appElab (i := hi _) r.term (Elab.basic .hi trivial))
    (appElab (i := hi _) s.term (Elab.basic .hi trivial))

theorem transportType {A B : Family X} {a : Expr} {u : A.d.Bounded} {v : B.d.Bounded}
    (e : B = A) (t : Elab (.ty G a A u)) : Elab (.ty G a B v) := by
  subst B
  exact t

theorem Reads.detect (r : Reads G i f) (s : Reads G j h) :
    Elab (.ty G
      (.bind .pi (rawAt i j .lo) (.bind .pi (rawAt (i+1) (j+1) .hi)
        (.two .ident (.var (i+2)) (.var (j+2))))) (Phoa.detect f h)
      (small.identity.pi (small.identity.pi (small.pi small).identity))) := by
  let B := starts f h
  let C := ends f h
  let a := rawAt i j .lo
  let b := rawAt (i+1) (j+1) .hi
  let H : Scope.Frame (g.bind a) B.total := G.snoc .plain .one B
  have rh := r.snoc a B
  have sh := s.snoc a B
  have v : Elab (.ty H b C small.identity) :=
    transportType (endType f h) (rh.high sh)
  have ry : Reads (g := (g.bind a).bind b) (H.snoc .plain .one C)
      (i+2) (change f (Phoa.forget f h)) := by
    have w := rh.snoc b C
    rw [change_twice] at w
    exact w
  have sy : Reads (g := (g.bind a).bind b) (H.snoc .plain .one C)
      (j+2) (change h (Phoa.forget f h)) := by
    have w := sh.snoc b C
    rw [change_twice] at w
    exact w
  exact (r.low s).pi (v.pi (fnElab.ident ry.term sy.term))

theorem detectElab (G : Scope.Frame g X) :
    Elab (.ty G (Syntax.detect 0) (detectType X)
      ((small.pi small).pi ((small.pi small).pi
        (small.identity.pi (small.identity.pi (small.pi small).identity))))) :=
  fnElab.pi (fnElab.pi (((Reads.last G).snoc rawFn (fn _)).detect
    (Reads.last (g := g.bind rawFn) (G.snoc .plain .one (fn X)))))

theorem principleElab (G : Scope.Frame g X) :
    Elab (.ty G (Syntax.principle 0) (principleType X)
      (((small.pi small).pi small.identity).sigma
        ((small.pi small).pi ((small.pi small).pi
          (small.identity.pi (small.identity.pi (small.pi small).identity)))))) :=
  (orderedElab G).sigma (transportType (v := (small.pi small).pi ((small.pi small).pi
    (small.identity.pi (small.identity.pi (small.pi small).identity))))
    (detectType_pull (orderedType X).projection).symm
    (detectElab (g := g.bind (Syntax.ordered 0)) (G.snoc .plain .one (orderedType X))))

end A2.Phoa
end RSTT.Triangulated.Context
