import Semantics.Graph.Observations

/-!
# Type-indexed partial equivalence relations

An environment for an open judgment consists of two related stores.
Formation controls the dependence of the relation on that environment.
The same raw λ can be interpreted at many function types. Its relation
tests only the inputs demanded by the particular domain.
-/
namespace RSTT.Semantics.Graph
open RSTT.Ordinary RSTT.Interpretation
open Relative (push tail push_tail pull_weaken pull_lift pull_single)
universe u v
variable {S : Signature} {T : Theory S} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m k l i j : Nat} {I : Cube S}

noncomputable section
open Classical

abbrev Relation (M : Interpretation S) (G : Ground) := Obs M G → Obs M G → Prop

/-- The graph model for unit permits all members of a chosen pointed
set. The singleton instance enforces the usual unit equation. -/
def rel {n m : Nat} (ρ : M.Env n) (γ : Store M G m) : Ty S n m → Relation M G
  | .unit => fun u v => ∃ x, u = ground x ∧ v = ground x
  | .path A a b => fun _ _ => rel ρ γ A (term ρ γ a) (term ρ γ b)
  | .pi A P => fun f g => ∀ x y, rel ρ γ A x y →
      rel ρ (push γ x) P (app f x) (app g y)
  | .sigma A P => fun u v => rel ρ γ A (left u) (left v) ∧
      rel ρ (push γ (left u)) P (right u) (right v)
  | .ext φ ψ A a => fun f g =>
      (∀ x, M.Contains ψ x → rel (push ρ x) γ A (atPt f x) (atPt g x)) ∧
      (∀ x, M.Contains φ x → rel (push ρ x) γ A (atPt f x) (term (push ρ x) γ a))

/-- The recursive clauses on Π and Σ include variation of the family
along related elements, including different representatives of one input. -/
def Good {n m : Nat} (ρ : M.Env n) (γ δ : Store M G m) : Ty S n m → Prop
  | .unit => True
  | .path A a b => Good ρ γ δ A ∧
      rel ρ γ A (term ρ γ a) (term ρ δ a) ∧ rel ρ γ A (term ρ γ b) (term ρ δ b)
  | .pi A P | .sigma A P => Good ρ γ δ A ∧
      ∀ x y, rel ρ γ A x y → Good ρ (push γ x) (push δ y) P
  | .ext φ ψ A a => (∀ x, M.Contains φ x → M.Contains ψ x) ∧
      (∀ x, M.Contains ψ x → Good (push ρ x) γ δ A) ∧
      (∀ x, M.Contains φ x → rel (push ρ x) γ A (term (push ρ x) γ a) (term (push ρ x) δ a))

structure PER (R : Relation M G) : Prop where
  symm : ∀ {x y}, R x y → R y x
  trans : ∀ {x y z}, R x y → R y z → R x z

variable {R : Relation M G} {ρ : M.Env n} {γ δ ε : Store M G m} {A : Ty S n m}
variable {a b c d : Obs M G}

theorem PER.ll (p : PER R) (e : R a b) : R a a := p.trans e (p.symm e)
theorem PER.rr (p : PER R) (e : R a b) : R b b := p.trans (p.symm e) e

theorem PER.change (p : PER R) (e : R a b) (h : R c d) : R a c ↔ R b d :=
  ⟨fun v => p.trans (p.symm e) (p.trans v h), fun v => p.trans e (p.trans v (p.symm h))⟩

structure Stable (R Q : Relation M G) : Prop where
  per : PER R
  same : R = Q

theorem Stable.change {Q : Relation M G} (p : Stable R Q) (e : R a b) (h : R c d) :
    R a c ↔ Q b d := p.same ▸ p.per.change e h

/-- Formation supplies both a PER and equality along related stores. -/
theorem Good.stable {n m : Nat} {ρ : M.Env n} {γ δ : Store M G m} {A : Ty S n m}
    (h : Good ρ γ δ A) : Stable (rel ρ γ A) (rel ρ δ A) := by
  match A with
  | .unit =>
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · rintro _ _ ⟨x, hx, hy⟩
      exact ⟨x, hy, hx⟩
    · rintro _ _ _ ⟨x, hx, hy⟩ ⟨y, k, hz⟩
      exact ⟨x, hx, hz.trans (k.symm.trans hy)⟩
  | .path A a b =>
    have p := stable h.1
    refine ⟨⟨fun u => u, fun u _ => u⟩, ?_⟩
    funext x y
    exact propext (p.change h.2.1 h.2.2)
  | .pi A P =>
    have p := stable h.1
    have q := fun x y hxy => stable (h.2 x y hxy)
    have change : ∀ {x y}, rel ρ γ A x y → rel ρ (push γ x) P = rel ρ (push γ y) P :=
      fun {x y} e => (q x y e).same.trans (q y y (p.per.rr e)).same.symm
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro f g e x y r
      rw [change r]
      exact (q y y (p.per.rr r)).per.symm (e y x (p.per.symm r))
    · intro f g k e d x y r
      exact (q x y r).per.trans (e x x (p.per.ll r)) (d x y r)
    · funext f g
      simp only [rel, ← p.same]
      refine forall_congr fun x => forall_congr fun y => forall_congr fun e => ?_
      rw [(q x x (p.per.ll e)).same]
  | .sigma A P =>
    have p := stable h.1
    have q := fun x y hxy => stable (h.2 x y hxy)
    have change : ∀ {x y}, rel ρ γ A x y → rel ρ (push γ x) P = rel ρ (push γ y) P :=
      fun {x y} e => (q x y e).same.trans (q y y (p.per.rr e)).same.symm
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro f g e
      refine ⟨p.per.symm e.1, ?_⟩
      rw [← change e.1]
      exact (q _ _ e.1).per.symm e.2
    · intro f g k e d
      refine ⟨p.per.trans e.1 d.1, (q _ _ e.1).per.trans e.2 ?_⟩
      rw [change e.1]
      exact d.2
    · funext f g
      simp only [rel, ← p.same]
      by_cases e : rel ρ γ A (left f) (left g)
      · rw [(q _ _ (p.per.ll e)).same]
      · simp only [e, false_and]
  | .ext φ ψ A a =>
    have p := fun x e => stable (h.2.1 x e)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro f g e
      refine ⟨fun x u => (p x u).per.symm (e.1 x u), ?_⟩
      intro x u
      let r := (p x (h.1 x u)).per
      exact r.trans (r.symm (e.1 x (h.1 x u))) (e.2 x u)
    · intro f g k e d
      exact ⟨fun x u => (p x u).per.trans (e.1 x u) (d.1 x u), e.2⟩
    · funext f g
      simp only [rel]
      congr 1
      · refine forall_congr fun x => forall_congr fun u => ?_
        rw [(p x u).same]
      · refine forall_congr fun x => forall_congr fun u => ?_
        have s := p x (h.1 x u)
        have q := h.2.2 x u
        rw [← s.same]
        exact propext ⟨fun t => s.per.trans t q, fun t => s.per.trans t (s.per.symm q)⟩
termination_by structural A

theorem Good.per (h : Good ρ γ δ A) : PER (rel ρ γ A) := h.stable.per

theorem Good.same (h : Good ρ γ δ A) : rel ρ γ A = rel ρ δ A := h.stable.same

theorem Good.flip {n m : Nat} {ρ : M.Env n} {γ δ : Store M G m} {A : Ty S n m}
    (h : Good ρ γ δ A) : Good ρ δ γ A := by
  match A with
  | .unit => trivial
  | .path A a b =>
    refine ⟨flip h.1, ?_, ?_⟩
    · rw [← h.1.same]
      exact h.1.per.symm h.2.1
    · rw [← h.1.same]
      exact h.1.per.symm h.2.2
  | .pi A P | .sigma A P =>
    refine ⟨flip h.1, ?_⟩
    intro x y e
    rw [← h.1.same] at e
    exact flip (h.2 y x (h.1.per.symm e))
  | .ext φ ψ A a =>
    refine ⟨h.1, fun x e => flip (h.2.1 x e), ?_⟩
    intro x e
    have u := h.2.1 x (h.1 x e)
    rw [← u.same]
    exact u.per.symm (h.2.2 x e)
termination_by structural A

theorem Good.trans {n m : Nat} {ρ : M.Env n} {γ δ ε : Store M G m} {A : Ty S n m}
    (h : Good ρ γ δ A) (k : Good ρ δ ε A) : Good ρ γ ε A := by
  match A with
  | .unit => trivial
  | .path A a b =>
    refine ⟨trans h.1 k.1, h.1.per.trans h.2.1 ?_, h.1.per.trans h.2.2 ?_⟩
    · rw [h.1.same]
      exact k.2.1
    · rw [h.1.same]
      exact k.2.2
  | .pi A P | .sigma A P =>
    refine ⟨trans h.1 k.1, ?_⟩
    intro x y e
    refine trans (h.2 x y e) (k.2 y y ?_)
    rw [← h.1.same]
    exact h.1.per.rr e
  | .ext φ ψ A a =>
    refine ⟨h.1, fun x e => trans (h.2.1 x e) (k.2.1 x e), ?_⟩
    intro x e
    have r := h.2.1 x (h.1 x e)
    apply r.per.trans (h.2.2 x e)
    rw [r.same]
    exact k.2.2 x e
termination_by structural A

theorem Good.ll (h : Good ρ γ δ A) : Good ρ γ γ A := h.trans h.flip

end
end RSTT.Semantics.Graph
