import TriangulatedModel.RussellFlat
import TriangulatedModel.RussellVariables

/-!
# Path action, expansion and conversion

Use the same semantic endpoints on both sides of the computation.
An arbitrary path can be checked against the identity type with
two beta expansions, then read back at the original type.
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


namespace Context.Russell
open TT (Expr)
open FlatParameters
variable {g : Env} {X : Cubes.{u+1}} {G : Scope.Frame g X}
  {a b f x y p : Expr} {A B : Family X} {v : (arrow A B).Value} {s t : A.Value}

theorem Elab.apRefl (hf : Elab (.tm G f (Expr.fn a b) (arrow A B) v))
    (hx : Elab (.tm G x a A s)) :
    let u := Expr.two .ap f (.one .refl x)
    let r := Expr.one .refl (.two .app f x)
    let T := Expr.two .ident (.two .app f x) (.two .app f x)
    let z := Russell.atArgument A B v s
    Conv u r ∧ Elab (.tm G u T (B.identity z z) (B.refl z)) ∧
      Elab (.tm G r T (B.identity z z) (B.refl z)) := by
  refine ⟨.apRefl,?_,(hf.atArgument hx).refl⟩
  have k := hf.ap hx hx hx.refl
  unfold FunctionPath.ap at k
  rw [Family.ap_refl] at k
  exact k

def redex (a x : Expr) := Expr.two .app (.bind .lam a (.var 0)) x

variable {h : A.d.Bounded} (ha : Elab (.ty G a A h))
    (hx : Elab (.tm G x a A s)) (hy : Elab (.tm G y a A t))
    {w : (A.identity s t).Value} (hp : Elab (.tm G p (.two .ident x y) (A.identity s t) w))

include ha hx

theorem Elab.redex : Elab (.tm G (Russell.redex a x) a A s) := by
  have b : Elab (.tm G (Russell.redex a x) a A (Russell.atArgument A A (A.lam A.again A.var) s)) :=
    (Elab.identity ha).atArgument hx
  have e : Russell.atArgument A A (A.lam A.again A.var) s = s := by
    apply Subtype.ext
    change (A.app A.again (A.lam A.again A.var) s).val = s.val
    rw [Family.app_beta]
    exact A.graph_coord s
  rw [e] at b
  exact b

include hy hp

theorem Elab.expandPath :
    Elab (.tm G p (.two .ident (Russell.redex a x) (Russell.redex a y)) (A.identity s t) w) :=
  Elab.expand (x := .var 0) (y := .var 0) (z := x) (w := y) (l := a) (r := a)
    (ha.ident (ha.redex hx) (ha.redex hy)) hp

omit hp in
theorem Elab.convertPath (e : Elab (.tm G p
    (.two .ident (Russell.redex a x) (Russell.redex a y)) (A.identity s t) w)) :
    Elab (.tm G p (.two .ident x y) (A.identity s t) w) :=
  e.conv (ha.ident hx hy)
    (.two (Conv.beta (x := .var 0)) (Conv.beta (x := .var 0)))

end Context.Russell
end RSTT.Triangulated
