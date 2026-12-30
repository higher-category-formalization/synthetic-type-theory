import TriangulatedModel.Russell

/-!
# Flat elimination, the action on functions and the path comparison

Both sides of the three source computations have the same semantic
value. The comparison of identity types is the function used in the
internal proof of Axiom 3.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
open RSTT.LICS
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory

open ModeAction
open FlatParameters (Env Conv)
open TT (Expr)
namespace Russell

variable {g : Env} {X : Cubes.{u+1}} {G : Scope.Frame g X} {a b x y f : Expr}

def atArgument {X : Cubes.{u+1}} (A B : Family X)
    (v : (A.pi (B.pull A.projection)).Value) (u : A.Value) : B.Value :=
  ⟨(A.app _ v u).val,by
    have e : (A.app _ v u).val ≫ B.d.p = A.graph u ≫ A.projection ≫ B.name := (A.app _ v u).2
    rw [e,Family.graph_projection_assoc]⟩

theorem Elab.atArgument {A B : Family X}
    {v : (A.pi (B.pull A.projection)).Value} {u : A.Value}
    (hf : Elab (.tm G f (Expr.fn a b) (A.pi (B.pull A.projection)) v))
    (hx : Elab (.tm G x a A u)) :
    Elab (.tm G (.two .app f x) b B (Russell.atArgument A B v u)) := by
  have e : Elab (.tm G (.two .app f x) (Expr.subst 0 x (b.wk 0))
      ((B.pull A.projection).pull (A.graph u)) (A.app _ v u)) :=
    Elab.app hf hx
  rw [Expr.sub_wk] at e
  have same {D : Display.{u+1}} {m n : X ⟶ D.V}
      {s : (Family.mk D m).Value} {t : (Family.mk D n).Value}
      (w : Elab (.tm G (.two .app f x) b (Family.mk D m) s)) (q : s.val = t.val) :
      Elab (.tm G (.two .app f x) b (Family.mk D n) t) := by
    have r : m = n := s.2.symm.trans ((congrArg (· ≫ D.p) q).trans t.2)
    subst n
    rw [← Subtype.ext q]
    exact w
  exact same (D := B.d) (m := A.graph u ≫ A.projection ≫ B.name) (n := B.name)
    (s := A.app _ v u) (t := Russell.atArgument A B v u) e rfl

open Locked

variable {A B : Family ((lock .flat).obj X)} {h : A.d.Bounded} {k : B.d.Bounded}
    {u v : A.Value} {t : (Mapping.fn .flat A B).Value}

theorem Elab.outBeta
    (ha : Elab (.ty (g := g.lock .flat) (G.locked .flat) a A h))
    (hx : Elab (.tm (g := g.lock .flat) (G.locked .flat) x a A u)) :
    Conv (.one .out (.one .introFlat x)) x ∧
    Elab (.tm G (.one .out (.one .introFlat x)) a (unlocked A)
      (substitute u ((key accessFlat).app X))) ∧
    Elab (.tm G x a (unlocked A) (substitute u ((key accessFlat).app X))) := by
  refine ⟨.extract,?_,hx.fromLock⟩
  rw [← out_beta A h u]
  exact (ha.introFlat hx).out

theorem map_beta :
    Russell.atArgument (smallBox .flat A h) (smallBox .flat B k)
      (Mapping.action .flat A B (flatDisplay A.d h) (flatDisplay B.d k) t)
      (introSmall A h u) =
      introSmall B k (Russell.atArgument A B t u) :=
  Subtype.ext (Mapping.action_beta .flat A B (flatDisplay A.d h) (flatDisplay B.d k) t u)

theorem Elab.mapFlatBeta
    (ha : Elab (.ty (g := g.lock .flat) (G.locked .flat) a A h))
    (hb : Elab (.ty (g := g.lock .flat) (G.locked .flat) b B k))
    (hf : Elab (.tm (g := g.lock .flat) (G.locked .flat) f (Expr.fn a b) (Mapping.fn .flat A B) t))
    (hx : Elab (.tm (g := g.lock .flat) (G.locked .flat) x a A u)) :
    Conv (.two .app (.one .mapFlat f) (.one .introFlat x)) (.one .introFlat (.two .app f x)) ∧
    Elab (.tm G (.two .app (.one .mapFlat f) (.one .introFlat x)) (.one .flat b)
      (smallBox .flat B k) (introSmall B k (Russell.atArgument A B t u))) ∧
    Elab (.tm G (.one .introFlat (.two .app f x)) (.one .flat b)
      (smallBox .flat B k) (introSmall B k (Russell.atArgument A B t u))) := by
  refine ⟨.mapFlat,?_,hb.introFlat (hf.atArgument hx)⟩
  rw [← map_beta (h := h)]
  exact (ha.mapFlat hb hf).atArgument (ha.introFlat hx)

theorem Elab.flatAction
    (ha : Elab (.ty (g := g.lock .flat) (G.locked .flat) a A h))
    (hx : Elab (.tm (g := g.lock .flat) (G.locked .flat) x a A u))
    (hy : Elab (.tm (g := g.lock .flat) (G.locked .flat) y a A v)) :
    Elab (.tm G (.two .flatId x y) (FlatParameters.axiom3 0 a x y)
      (smallIsEquiv .flat A h u v) (smallAxiom3 .flat A h u v)) ∧
    WeakEquivalence (pathComparison A h u v) ∧
    trivialFibrations _ (smallIsEquiv .flat A h u v).projection :=
  ⟨ha.flatId hx hy (ha.flatPaths hx hy),flatPathWeak _ _ _ _,flatPathProof _ _ _ _⟩

theorem Elab.flatPathBeta
    (ha : Elab (.ty (g := g.lock .flat) (G.locked .flat) a A h))
    (hx : Elab (.tm (g := g.lock .flat) (G.locked .flat) x a A u)) :
    let s := Expr.two .app (FlatParameters.pathMap 0 a x x) (.one .refl (.one .introFlat x))
    let r := Expr.one .introFlat (.one .refl x)
    let z := introSmall (A.identity u u) h.identity (A.refl u)
    Conv s r ∧ Elab (.tm G s (FlatParameters.pathTarget x x) (flatTarget A h u u) z) ∧
      Elab (.tm G r (FlatParameters.pathTarget x x) (flatTarget A h u u) z) := by
  refine ⟨FlatParameters.pathMapBeta _ _ _,?_,(ha.ident hx hx).introFlat hx.refl⟩
  have e : Russell.atArgument (flatSource A h u u) (flatTarget A h u u)
      (flatPathMap A h u u) ((smallBox .flat A h).refl (introSmall A h u)) =
      introSmall (A.identity u u) h.identity (A.refl u) := Subtype.ext (flatPathRefl A h u)
  rw [← e]
  exact (ha.flatPaths hx hx).atArgument (ha.introFlat hx).refl

end Russell
end RSTT.Triangulated.Context
