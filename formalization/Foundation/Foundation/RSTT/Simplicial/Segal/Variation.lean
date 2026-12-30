import Foundation.RSTT.Simplicial.Segal.Route

/-!
# Varying the three paths

First move the long edge and the upper face as a single based pair.
Then use J on p and q with r reflexive, and finally on r. This order
avoids moving an unrelated suffix across a path induction.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A : Ty sig n m} {x y z w f g h a b c d u v i j : Tm sig n m} {σ : TSub sig n m l}

namespace Spine

variable (S : Spine n m)

/-- Put the last edge at the composite h ∘ a. -/
def tip (α a b p q : Tm sig n m) :=
  S.problem α a b (S.right a) p q (.refl (S.right a))

def start (α : Tm sig n m) := S.tip α S.fg S.gh (.refl S.fg) (.refl S.gh)

theorem tip_sub (α a b p q : Tm sig n m) (σ : TSub sig n m l) :
    (S.tip α a b p q).sub σ =
    (S.sub σ).tip (α.sub σ) (a.sub σ) (b.sub σ) (p.sub σ) (q.sub σ) := by
  rw [tip, problem_sub]
  rfl

theorem gh_sub (σ : TSub sig n m l) : S.gh.sub σ = (S.sub σ).gh := rfl

theorem source_sub (σ : TSub sig n m l) : S.source.sub σ = (S.sub σ).source :=
  hom_sub _ _ _ _

theorem target_sub (σ : TSub sig n m l) : S.target.sub σ = (S.sub σ).target :=
  hom_sub _ _ _ _

theorem long_sub (σ : TSub sig n m l) : S.long.sub σ = (S.sub σ).long :=
  hom_sub _ _ _ _

namespace Typed
variable {S : Spine n m} {α p q r : Tm sig n m} (t : Typed B Γ S α)
include t

def initialP : HasType B Γ (.refl S.fg) (.path S.source S.fg S.fg) :=
  .introId (composeEdge t.segal t.first t.second).arrow

def initialQ : HasType B Γ (.refl S.gh) (.path S.target S.gh S.gh) :=
  .introId (composeEdge t.segal t.second t.third).arrow

def rightAt (u : HasType B Γ p (.path S.source S.fg a)) :
    HasType B Γ (S.right a) S.long :=
  (composeEdge t.segal (asCellTyped t.segal t.first t.second u).diag t.third).arrow

def tipForm (u : HasType B Γ p (.path S.source S.fg a))
    (v : HasType B Γ q (.path S.target S.gh b)) :
    IsType B Γ (S.tip α a b p q) :=
  t.form u v (.introId (t.rightAt u))

def genericR (u : HasType B Γ p (.path S.source S.fg a))
    (v : HasType B Γ q (.path S.target S.gh b)) :
    IsType B ((Γ.snoc S.long).snoc (S.long.fromPoint (S.right a)))
      ((S.sub TSub.dropTwo).problem (α.sub TSub.dropTwo) (a.sub TSub.dropTwo)
        (b.sub TSub.dropTwo) (.var 1) (p.sub TSub.dropTwo) (q.sub TSub.dropTwo) (.var 0)) := by
  have e := (t.rightAt u).genericPath
  rw [long_sub] at e
  let w := e.regular.ctx
  let l : TypedSubst B Γ _ TSub.dropTwo := (TypedSubst.shift w.openCtx.1).comp (.shift w)
  exact (t.subst l).form (by rw [← source_sub]; exact u.replace l)
    (by rw [← target_sub]; exact v.replace l) e

/-- Starting with any long edge d and its path r is enough. -/
def reduceR (u : HasType B Γ p (.path S.source S.fg a))
    (v : HasType B Γ q (.path S.target S.gh b))
    (k : HasType B Γ r (.path S.long (S.right a) d))
    (z : Witness B Γ (S.problem α a b d p q r)) : Witness B Γ (S.tip α a b p q) := by
  let x := t.rightAt u
  let e := Derivation.introId x
  let c := PathEnd.contractible .left x
  let M := t.genericR u v
  have y := Contractible.extendPair (P := S.long.fromPoint (S.right a)) (d := z.term) c M k.regular.out.openPath.2.2
    (b := r) (by rw [Ty.fromPoint_inst]; exact k) (by
      simp only [problem_sub, drop, Tm.drop_two, Tm.sub]
      exact z.typed)
  have h := y.1.subst (TypedSubst.two (P := S.long.fromPoint (S.right a)) x (b := .refl (S.right a)) (by rw [Ty.fromPoint_inst]; exact e))
  simp only [problem_sub, drop, Tm.drop_two, Tm.sub] at h
  exact h

def varyP (z : Witness B Γ (S.start α))
    (u : HasType B Γ p (.path S.source S.fg a)) :
    Witness B Γ (S.tip α a S.gh p (.refl S.gh)) := by
  have e := (composeEdge t.segal t.first t.second).arrow.genericPath
  let w := e.regular.ctx
  let l : TypedSubst B Γ _ TSub.dropTwo := (TypedSubst.shift w.openCtx.1).comp (.shift w)
  let g := t.subst l
  have i : HasType B ((Γ.snoc S.source).snoc (S.source.fromPoint S.fg)) (.var 0) (.path (S.sub TSub.dropTwo).source
      (S.sub TSub.dropTwo).fg (.var 1)) := by rw [← source_sub]; exact e
  have h := Witness.inductPath (g.tipForm i g.initialQ) (by
    simp only [tip_sub, Tm.sub, gh_sub, drop, Tm.drop_two]
    exact z) u
  simp only [tip_sub, Tm.sub, gh_sub, drop, Tm.drop_two] at h
  exact h

def varyQ (z : Witness B Γ (S.tip α a S.gh p (.refl S.gh)))
    (u : HasType B Γ p (.path S.source S.fg a))
    (v : HasType B Γ q (.path S.target S.gh b)) : Witness B Γ (S.tip α a b p q) := by
  have e := (composeEdge t.segal t.second t.third).arrow.genericPath
  let w := e.regular.ctx
  let l : TypedSubst B Γ _ TSub.dropTwo := (TypedSubst.shift w.openCtx.1).comp (.shift w)
  have i : HasType B ((Γ.snoc S.target).snoc (S.target.fromPoint S.gh)) (.var 0) (.path (S.sub TSub.dropTwo).target
      (S.sub TSub.dropTwo).gh (.var 1)) := by rw [← target_sub]; exact e
  let M := (t.subst l).tipForm (a := a.sub TSub.dropTwo) (p := p.sub TSub.dropTwo)
    (by rw [← source_sub]; exact u.replace l) i
  have h := Witness.inductPath M (by
    simp only [tip_sub, Tm.sub, drop, Tm.drop_two]
    exact z) v
  simp only [tip_sub, Tm.sub, drop, Tm.drop_two] at h
  exact h

def solve (z : Witness B Γ (S.start α))
    (u : HasType B Γ p (.path S.source S.fg a))
    (v : HasType B Γ q (.path S.target S.gh b))
    (k : HasType B Γ r (.path S.long (S.right a) d)) :
    Witness B Γ (S.problem α a b d p q r) := by
  have h := Witness.inductPath (t.genericR u v) (by
    simp only [problem_sub, Tm.sub, drop, Tm.drop_two]
    exact t.varyQ (t.varyP z u) u v) k
  simp only [problem_sub, Tm.sub, drop, Tm.drop_two] at h
  exact h

end Typed
end Spine

end RSTT.Simplicial.Segal
