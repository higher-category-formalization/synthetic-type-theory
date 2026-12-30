import Foundation.Semantics.Descent.Structural
import Foundation.RSTT.Ordinary.Declarations

/-!
# Interpreting a family declared in a mixed context

Each slot is represented by its open instance at the identity tuple.
Reindexing a single semantic family accounts for all occurrences.
The equality argument uses only the coordinates of shorter telescopes
and the induction hypotheses for the ordinary components.
-/
namespace RSTT.Descent
open Ordinary Semantics Classifying
universe o h t s
variable {S : Signature} {T : Language S} {M : CwF.{o,h,t,s}}
  {R : Arity S} {i n m : Nat} {B : Base T n} {Γ : Ctx S n m}
  {ρ : PSub S R.n n} {σ : TSub S n R.m m}

namespace Declaration

def context (v : T.Valid) (a : T.entries[i]? = some R) : Context T :=
  ⟨_,_,_,_,v.lookup a⟩

def family (v : T.Valid) (a : T.entries[i]? = some R) : Code (context v a) :=
  ⟨_,generic v a⟩

def inputs (a : T.entries[i]? = some R) (d : IsType B Γ (.symbol i ρ σ)) :
    Subst.Typed (arityBase T R) R.tel B Γ ⟨ρ,σ⟩ := by
  generalize h : Ty.symbol i ρ σ = A at d
  cases d <;> try contradiction
  case symbolF σ' p w u =>
    rename_i R' i' b ρ'
    have eq := (Ty.symbol.inj h).2.2.1
    subst i
    rw [a] at b
    cases b
    cases h
    refine ⟨p,w,fun j => ?_⟩
    rw [Ctx.lookup_ps]
    exact u j

def application (v : T.Valid) (a : T.entries[i]? = some R) {Δ : Context T}
    (f : Arrow Δ (context v a)) : Code Δ :=
  ⟨_,useSymbol a f.ok⟩

theorem generic_pull (v : T.Valid) (a : T.entries[i]? = some R) {Δ : Context T}
    (f : Arrow Δ (context v a)) :
    ((family v a).pull f).expr = (application v a f).expr := rfl

end Declaration
namespace Coordinates
variable {D : Coordinates T M}

/-- An assignment over the specified interpretations of arity contexts.
No assumption about the fibers of the assigned families. -/
def Assignment (v : T.Valid) (obj : Context T → M.Con) :=
  ∀ {i : Nat} {R : Arity S} (a : T.entries[i]? = some R),
    M.Ty (obj (Declaration.context v a))

def assign (D : Coordinates T M) (v : T.Valid) : Assignment (M := M) v D.obj :=
  fun a => D.ty (Declaration.family v a)

theorem Basic.apply_symbol (L : D.Basic) (v : T.Valid) (a : T.entries[i]? = some R)
    {Δ : Context T} (f : Arrow Δ (Declaration.context v a)) :
    M.subTy (D.assign v a) (L.eval f) = D.ty (Declaration.application v a f) :=
  (L.code f _).trans (L.tyRaw (Declaration.generic_pull v a f))

theorem Basic.unique_assignment (L : D.Basic) (v : T.Valid)
    (P : Assignment (M := M) v D.obj)
    (h : ∀ {i : Nat} {R : Arity S} (a : T.entries[i]? = some R)
      {Δ : Context T} (f : Arrow Δ (Declaration.context v a)),
      M.subTy (P a) (L.eval f) = D.ty (Declaration.application v a f)) :
    Eq (α := Assignment (M := M) v D.obj) P (D.assign v) := by
  funext i R a
  have q := h a (Arrow.identity _)
  rw [L.unit, M.subTy_id] at q
  exact q.trans (L.tyRaw rfl)

variable {η : PSub S R.n n} {τ : TSub S n R.m m}

theorem Coherent.symbol (L : D.Coherent) (v : T.Valid) (a : T.entries[i]? = some R)
    (e : Classifying.BaseEq (arityBase T R) B ρ η)
    (u : ∀ j, TmEq B Γ (σ j) (τ j) (inputType R ρ σ j))
    (h : ∀ j, D.TermEq B Γ (σ j) (τ j) (inputType R ρ σ j)) :
    D.TypeEq B Γ (.symbol i ρ σ) (.symbol i η τ) := by
  intro w x y
  let f : Arrow (fiber w) (Declaration.context v a) := ⟨_, Declaration.inputs a x⟩
  let g : Arrow (fiber w) (Declaration.context v a) := ⟨_, Declaration.inputs a y⟩
  have eq := L.congr (f := f) (g := g) ⟨e,u⟩ h
  refine (L.tyRaw (A := family w x) (B := Declaration.application v a f) rfl).trans ?_
  rw [← L.toBasic.apply_symbol, eq, L.toBasic.apply_symbol]
  exact L.tyRaw rfl

end Coordinates
end RSTT.Descent
