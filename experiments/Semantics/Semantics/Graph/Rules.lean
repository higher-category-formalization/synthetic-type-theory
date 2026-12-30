import Semantics.Graph.Context

/-!
# Semantic rules at dependent types
-/
namespace RSTT.Semantics.Graph
open RSTT.Ordinary RSTT.Interpretation
open Relative (push tail push_tail pull_weaken pull_lift pull_single)
universe u v
variable {S : Signature} {T : Theory S} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m k l i j : Nat} {I : Cube S}

noncomputable section
open Classical

variable {B : Base T n} {Γ : Ctx S n m} {ρ : M.Env n} {γ δ : Store M G m}
  {A D : Ty S n m} {P Q : Ty S n (m+1)} {z : Judgment S n m}
  {a b c d : Tm S n m}

/-- Reflexivity across related stores for both endpoints of a term equation. -/
theorem both (w : Valid B Γ ρ γ δ)
    (h : ∀ {α β : Store M G m}, Valid B Γ ρ α β → Result ρ α β Γ (.eq a b A)) :
    rel ρ γ A (term ρ γ a) (term ρ δ a) ∧ rel ρ γ A (term ρ γ b) (term ρ δ b) := by
  have cross := h w
  have p := cross.1.per
  have e := (h w.flip).2
  rw [← cross.1.same] at e
  exact ⟨p.trans (h w.ll).2 (p.symm e), p.trans (p.symm (h w.ll).2) cross.2⟩

/-- In a fiber of the path type, the endpoint agrees with the basepoint
according to the PER. They can have distinct graph representatives. -/
theorem based {C : Ty S n (m+2)} {u v : Obs M G}
    (g : Good ρ γ δ (Ty.jType A a C)) (e : rel ρ γ (C.atPath a (.refl a)) u v) :
    rel ρ γ (Ty.jType A a C) (lam fun _ => lam fun _ => u) (lam fun _ => lam fun _ => v) := by
  intro x y _ p q h
  rw [const_beta, const_beta, const_beta, const_beta]
  have r : rel ρ γ A (term ρ γ a) x := by
    simp only [rel, rel_sub, term_sub] at h
    exact h
  have t := (g.ll.2 _ _ r).2 (term ρ γ (.refl a)) p (by
    simp only [rel, rel_sub, term_sub]
    exact g.1.per.ll r)
  rw [← t.same]
  simp only [Ty.atPath, rel_sub, pullTerms_one, pullTerms_lift] at e
  exact e

theorem congr_pi (w : Valid B Γ ρ γ δ) (h : Result ρ γ δ Γ (.te A D))
    (e : ∀ {α β : Store M G (m+1)}, Valid B (Γ.snoc A) ρ α β →
      Result ρ α β (Γ.snoc A) (.te P Q)) :
    Result ρ γ δ Γ (.te (.pi A P) (.pi D Q)) := by
  refine ⟨⟨h.1, fun _ _ r => (e (w.extend h.1 r)).1⟩, ⟨h.2.1, ?_⟩, ?_⟩
  · intro x y r
    rw [← h.2.2] at r
    exact (e (w.extend h.1 r)).2.1
  · funext f g
    simp only [rel, ← h.2.2]
    refine forall_congr fun x => forall_congr fun y => forall_congr fun r => ?_
    rw [(e (w.extend h.1 r)).2.2]

theorem congr_sigma (w : Valid B Γ ρ γ δ) (h : Result ρ γ δ Γ (.te A D))
    (e : ∀ {α β : Store M G (m+1)}, Valid B (Γ.snoc A) ρ α β →
      Result ρ α β (Γ.snoc A) (.te P Q)) :
    Result ρ γ δ Γ (.te (.sigma A P) (.sigma D Q)) := by
  refine ⟨⟨h.1, fun _ _ r => (e (w.extend h.1 r)).1⟩, ⟨h.2.1, ?_⟩, ?_⟩
  · intro x y r
    rw [← h.2.2] at r
    exact (e (w.extend h.1 r)).2.1
  · funext f g
    simp only [rel, ← h.2.2]
    by_cases r : rel ρ γ A (left f) (left g)
    · rw [(e (w.extend h.1 r)).2.2]
    · simp only [r, false_and]

theorem congr_path (w : Valid B Γ ρ γ δ) (h : Result ρ γ δ Γ (.te A D))
    (e : ∀ {α β : Store M G m}, Valid B Γ ρ α β → Result ρ α β Γ (.eq a c A))
    (u : ∀ {α β : Store M G m}, Valid B Γ ρ α β → Result ρ α β Γ (.eq b d A)) :
    Result ρ γ δ Γ (.te (.path A a b) (.path D c d)) := by
  have i := both w e
  have j := both w u
  refine ⟨⟨h.1, i.1, j.1⟩, ⟨h.2.1, ?_⟩, ?_⟩
  · rw [← h.2.2]
    exact ⟨i.2, j.2⟩
  · funext x y
    simp only [rel, ← h.2.2]
    exact propext (h.1.per.change (e w.ll).2 (u w.ll).2)

theorem congr_ext {φ ψ : Shape I} {X Y : Ty S (n+1) m} {u v : Tm S (n+1) m}
    (w : Valid B Γ ρ γ δ) (inc : ∀ x, M.Contains φ x → M.Contains ψ x)
    (h : ∀ x, M.Contains ψ x →
      Result (push ρ x) γ δ (Γ.ps .weaken) (.te X Y))
    (e : ∀ {α β : Store M G m} {σ : M.Env (n+1)},
      Valid (B.over φ) (Γ.ps .weaken) σ α β →
      Result σ α β (Γ.ps .weaken) (.eq u v X)) :
    Result ρ γ δ Γ (.te (.ext φ ψ X u) (.ext φ ψ Y v)) := by
  refine ⟨⟨inc, fun x r => (h x r).1, ?_⟩, ⟨inc, fun x r => (h x r).2.1, ?_⟩, ?_⟩
  · intro x r
    exact (both (w.over r) e).1
  · intro x r
    rw [← (h x (inc x r)).2.2]
    exact (both (w.over r) e).2
  · funext f g
    simp only [rel]
    congr 1
    · refine forall_congr fun x => forall_congr fun r => ?_
      rw [(h x r).2.2]
    · refine forall_congr fun x => forall_congr fun r => ?_
      have p := h x (inc x r)
      have q := (e (w.ll.over r)).2
      rw [← p.2.2]
      exact propext ⟨fun t => p.1.per.trans t q, fun t => p.1.per.trans t (p.1.per.symm q)⟩

end
end RSTT.Semantics.Graph
