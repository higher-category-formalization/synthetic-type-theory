import TriangulatedModel.RussellVariables

/-!
# Univalence and its reflexivity computation for open Russell names
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


open FlatParameters (Env Conv)
open TT (Expr)
namespace Russell
variable {g : Env} {X : Cubes.{u+1}} {G : Scope.Frame g X} {a b p : Expr}
    {s t : (universeType X).Value}

theorem Elab.univalence (h : Elab (.tm G a (.univ 0) (universeType X) s))
    (k : Elab (.tm G b (.univ 0) (universeType X) t)) :
    Elab (.tm G (.two .ua a b) (FlatParameters.axiom1 0 a b) (Ua.invertible s t) (Ua.ua s t)) ∧
    WeakEquivalence (Ua.action s t) ∧ trivialFibrations _ (Ua.invertible s t).projection :=
  ⟨h.ua k (h.pathMap k),Ua.action_weak s t,Ua.ua_trivial s t⟩

theorem Elab.same {D : Display.{u+1}} {v w : X ⟶ D.V}
    {x : (Family.mk D v).Value} {y : (Family.mk D w).Value}
    (e : Elab (.tm G p a (Family.mk D v) x)) (h : x.val = y.val) :
    Elab (.tm G p a (Family.mk D w) y) := by
  have r : v = w := x.2.symm.trans ((congrArg (· ≫ D.p) h).trans y.2)
  subst w
  rw [← Subtype.ext h]
  exact e

def applied (s t : (universeType X).Value) (v : (Ua.equality s t).Value) :
    (Ua.equiv s t).Value :=
  ⟨v.val ≫ Ua.canonical.left,by
    have e : Ua.canonical.{u}.left ≫ Universe.Equivalences.display = Diagonal.endpoints Universe.U :=
      Over.w _
    change (_ ≫ _) ≫ Universe.Equivalences.display = Ua.pair s t
    rw [Category.assoc,e,← (Ua.equality s t).graph_coord v,Category.assoc,
      (Ua.square s t).w,Family.graph_projection_assoc]⟩

theorem Elab.pathApply (h : Elab (.tm G a (.univ 0) (universeType X) s))
    (k : Elab (.tm G b (.univ 0) (universeType X) t)) {v : (Ua.equality s t).Value}
    (r : Elab (.tm G p (.two .ident a b) (Ua.equality s t) v)) :
    Elab (.tm G (.two .app (FlatParameters.idToEquiv 0 a b) p)
      (FlatParameters.equivType a b) (Ua.equiv s t) (applied s t v)) := by
  have j := Elab.app (b := (FlatParameters.equivType a b).wk 0)
    (A := Ua.equality s t) (B := (Ua.equiv s t).pull (Ua.equality s t).projection)
    (h.pathMap k) r
  rw [Expr.sub_wk] at j
  exact Elab.same j (Ua.apply s t v)

theorem Elab.pathBeta (h : Elab (.tm G a (.univ 0) (universeType X) s)) :
    Elab (.tm G (.two .app (FlatParameters.idToEquiv 0 a a) (.one .refl a))
      (FlatParameters.equivType a a) (Ua.equiv s s) (applied s s ((universeType X).refl s))) ∧
    Conv (.two .app (FlatParameters.idToEquiv 0 a a) (.one .refl a)) (FlatParameters.Canonical.identityAt 0 a) ∧
    (applied s s ((universeType X).refl s)).val = s.val ≫ Ua.identityProof := by
  refine ⟨h.pathApply h h.refl,FlatParameters.Canonical.beta 0 a,?_⟩
  exact (Ua.apply s s ((universeType X).refl s)).symm.trans (Ua.compute s)

abbrev twoTypes (g : Env) := (g.bind (.univ 0)).bind (.univ 0)
abbrev twice (G : Scope.Frame g X) := types (types G)
abbrev earlier (X : Cubes.{u+1}) := change (variableCode X) (universeType (universeType X).total).projection

theorem Elab.earlier (G : Scope.Frame g X) :
    Elab (.tm (g := twoTypes g) (twice G) (.var 1) (.univ 0) (universeType _) (Russell.earlier X)) := by
  let p := (universeType (universeType X).total).projection
  let e : (g.bind (.univ 0)).Entry 0 .plain (.univ 0) :=
    Env.entry_zero.mpr ⟨rfl,LICS.Mode.refl _⟩
  let e' : (twoTypes g).Entry 1 .plain (.univ 0) := Env.entry_succ.mpr ⟨_,e,rfl⟩
  have h : Scope.Frame.atEntry (twice G) e' = (Scope.Frame.atEntry (types G) e).pull p := rfl
  rw [show Scope.Frame.atEntry (types G) e = ⟨(universeType X).d,(universeType X).coord⟩
      from last G (.univ 0) _ _] at h
  exact Elab.read e' h

theorem Elab.openUa (G : Scope.Frame g X) :
    Elab (.tm (g := twoTypes g) (twice G) (.two .ua (.var 1) (.var 0))
      (FlatParameters.axiom1 0 (.var 1) (.var 0))
      (Ua.invertible (Russell.earlier X) (Russell.variableCode _))
      (Ua.ua (Russell.earlier X) (Russell.variableCode _))) :=
  ((Elab.earlier G).univalence (Elab.variableCode (types G))).1

end Russell
end RSTT.Triangulated.Context
