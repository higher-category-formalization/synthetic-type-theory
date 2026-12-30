import Foundation.RSTT.Ordinary.Declarations
import Foundation.RSTT.Ordinary.Instantiation
import Foundation.Semantics.Classifying.Arrows

/-!
# Typed substitutions between declaration lists

The point theory stays fixed. A body is checked at the translated telescope
of its declaration. The additional output at a symbol formation remembers
the typed arguments even if the replacement erases all occurrences of them.
-/
namespace RSTT
open Ordinary Classifying

variable {S : Signature} {T : Language S} {n m k : Nat}
variable (E : List (Arity S))

def Ordinary.Base.retarget (B : Base T n) : Base ⟨T.topes, E⟩ n := ⟨B.cube, B.faces⟩

def Classifying.BaseEq.retarget (E : List (Arity S)) {n k : Nat}
    {B : Base T n} {U : Base T k} {ρ η : PSub S n k}
    (e : Classifying.BaseEq B U ρ η) :
    Classifying.BaseEq (B.retarget E) (U.retarget E) ρ η :=
  match e with
  | .refl p => .refl ⟨p.typed, p.wf, p.faces⟩
  | .symm r => .symm (r.retarget E)
  | .trans r f => .trans (r.retarget E) (f.retarget E)
  | .comp r f => .comp (r.retarget E) (f.retarget E)
  | .point (.whole a b h) => .point (.whole a b h)
  | .point (.onShape a b u v h) => .point (.onShape a b u v h)

namespace Ordinary.Replacement

def Typed (T : Language S) (E : List (Arity S)) (θ : Replacement S) :=
  ∀ {i : Nat} {D : Arity S}, T.entries[i]? = some D →
    IsType (arityBase ⟨T.topes,E⟩ D) (D.tel.inst θ) (θ i D.n D.m)

variable {E} {θ : Replacement S} {B : Base T n} {Γ : Ctx S n m} {z : Judgment S n m}

/-- For formation of a symbol, also keep the entire translated arity map. -/
structure Result (θ : Replacement S) (E : List (Arity S)) (B : Base T n) (Γ : Ctx S n m)
    (z : Judgment S n m) where
  out : Derivation (B.retarget E) (Γ.inst θ) (z.inst θ)
  args : ∀ {i : Nat} {D : Arity S} {ρ : PSub S D.n n} {σ : TSub S n D.m m},
    T.entries[i]? = some D → z = .ty (.symbol i ρ σ) →
    Subst.Typed (arityBase ⟨T.topes,E⟩ D) (D.tel.inst θ) (B.retarget E) (Γ.inst θ)
      ⟨ρ, TSub.inst θ σ⟩

variable {D : Arity S} {i : Nat} {ρ η : PSub S D.n n} {σ τ : TSub S n D.m m}

def formation (h : Typed T E θ) (e : T.entries[i]? = some D)
    (w : Result θ E B Γ .ctx) (p : BaseMap (arityBase T D) B ρ)
    (v : ∀ j, Result θ E B Γ (.tm (σ j) (inputType D ρ σ j))) :
    Result θ E B Γ (.ty (.symbol i ρ σ)) := by
  let f : Subst S D.n D.m n m := ⟨ρ, TSub.inst θ σ⟩
  have q : f.Typed (arityBase ⟨T.topes,E⟩ D) (D.tel.inst θ) (B.retarget E) (Γ.inst θ) := by
    refine ⟨⟨p.typed, p.wf, p.faces⟩, w.out, fun j => ?_⟩
    rw [Ctx.lookup_ps]
    have t := (v j).out
    simp only [Judgment.inst, inputType, Ty.replace_sub, Ty.inst_ps, Ctx.inst_lookup] at t
    exact t
  refine ⟨(h e).reindex q, ?_⟩
  intro i' D' ρ' σ' e' eq
  have eqi : i = i' := by
    injection eq with a
    exact (Ty.symbol.inj a).2.2.1
  subst i'
  rw [e] at e'
  cases e'
  cases eq
  exact q

def comparison (h : Typed T E θ) (e : T.entries[i]? = some D)
    (x : Result θ E B Γ (.ty (.symbol i ρ σ))) (y : Result θ E B Γ (.ty (.symbol i η τ)))
    (b : BaseEq (arityBase T D) B ρ η)
    (u : ∀ j, Result θ E B Γ (.eq (σ j) (τ j) (inputType D ρ σ j))) :
    Result θ E B Γ (.te (.symbol i ρ σ) (.symbol i η τ)) := by
  let X : Context ⟨T.topes,E⟩ := ⟨_,_,_,_,(h e).regular.ctx⟩
  let Y : Context ⟨T.topes,E⟩ := ⟨_,_,_,_,(x.args e rfl).terms.target⟩
  let f : Arrow Y X := ⟨_, x.args e rfl⟩
  let g : Arrow Y X := ⟨_, y.args e rfl⟩
  have r : f.Agree g := by
    refine ⟨b.retarget E, fun j => ?_⟩
    have t := (u j).out
    simp only [Judgment.inst, inputType, Ty.replace_sub, Ty.inst_ps, Ctx.inst_lookup] at t
    exact t
  exact ⟨r.types (h e), fun _ impossible => nomatch impossible⟩

end Ordinary.Replacement
end RSTT
