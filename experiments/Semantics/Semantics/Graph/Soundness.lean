import Semantics.Graph.Rules

/-!
# Relative soundness on the entire ordinary derivation family

This theorem takes a model of the cube and tope laws. The ordinary layer
is interpreted by the graph PERs, including ordinary λ. The hypothesis
about the cube and tope models has no ordinary-layer component.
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

set_option maxHeartbeats 1600000 in
/-- Each of the five judgments at a pair of related stores, with every
constructor of the current C presentation available throughout the tree. -/
theorem sound (ok : M.Models T) (d : Derivation B Γ z)
    (w : Valid B Γ ρ γ δ) : Result ρ γ δ Γ z := by
  induction d with
  | nil | unitF => trivial
  | snoc _ _ ih jh =>
    exact ⟨ih ⟨w.points, w.faces, w.ctx.1⟩, fun _ _ h => jh ⟨w.points, w.faces, h⟩⟩
  | pathF _ _ _ ih jh kh =>
    exact ⟨ih w, (jh w).2, (kh w).2⟩
  | piF _ _ ih jh | sigmaF _ _ ih jh =>
    exact ⟨ih w, fun _ _ h => jh (w.extend (ih w) h)⟩
  | var _ x => exact w.ctx.lookup x
  | unit => exact ⟨trivial, _, rfl, rfl⟩
  | idElim _ _ _ ih _ jh =>
    exact ⟨ih w, based (ih w) (jh w).2⟩
  | jBeta _ _ _ _ _ ih =>
    simp only [Result, term, const_beta]
    exact ih w
  | jEq _ _ _ _ _ ih _ _ _ jh =>
    exact ⟨(ih w).1, based (ih w).1 (jh w).2⟩
  | introId _ ih =>
    let p := ih w
    exact ⟨⟨p.1, p.2, p.2⟩, p.1.per.ll p.2⟩
  | lam _ _ ih jh | lamEq _ _ ih jh =>
    refine ⟨⟨ih w, fun _ _ h => (jh (w.extend (ih w) h)).1⟩, ?_⟩
    intro x y e
    rw [beta, beta]
    exact (jh (w.extend (ih w) e)).2
  | app _ _ ih jh =>
    simp only [Result, good_sub, rel_sub, pullTerms_one]
    exact ⟨(ih w).1.2 _ _ (jh w).2, (ih w).2 _ _ (jh w).2⟩
  | pair _ _ _ _ ih jh kh lh =>
    have p := (lh w).2
    rw [rel_sub, pullTerms_one] at p
    exact ⟨⟨ih w, fun _ _ h => jh (w.extend (ih w) h)⟩, (kh w).2, p⟩
  | fst _ ih | fstEq _ ih =>
    exact ⟨(ih w).1.1, (ih w).2.1⟩
  | snd _ ih =>
    simp only [Result, good_sub, rel_sub, pullTerms_one]
    exact ⟨(ih w).1.2 _ _ (ih w).2.1, (ih w).2.2⟩
  | conv _ _ ih jh | eqConv _ _ ih jh =>
    refine ⟨(jh w).2.1, ?_⟩
    rw [← (jh w).2.2]
    exact (ih w).2
  | tyRefl _ ih => exact ⟨ih w, ih w, rfl⟩
  | tySym _ ih => exact ⟨(ih w).2.1, (ih w).1, (ih w).2.2.symm⟩
  | tyTrans _ _ ih jh => exact ⟨(ih w).1, (jh w).2.1, (ih w).2.2.trans (jh w).2.2⟩
  | pathEq _ _ _ ih jh kh => exact congr_path w (ih w) (fun e => jh e) (fun e => kh e)
  | piEq _ _ _ _ ih jh => exact congr_pi w (ih w) (fun e => jh e)
  | sigmaEq _ _ _ _ ih jh => exact congr_sigma w (ih w) (fun e => jh e)
  | refl _ ih => exact ih w
  | sym _ ih =>
    refine ⟨(ih w).1, ?_⟩
    rw [(ih w).1.same]
    exact (ih w.flip).1.per.symm (ih w.flip).2
  | trans _ _ ih jh =>
    exact ⟨(ih w).1, (ih w).1.per.trans (ih w.ll).2 (jh w).2⟩
  | reflEq _ ih =>
    have r := (both w (fun e => ih e)).1
    exact ⟨⟨(ih w).1, r, r⟩, (ih w).1.per.ll r⟩
  | appEq _ _ _ ih jh kh =>
    refine ⟨(kh w).1, ?_⟩
    rw [rel_sub, pullTerms_one]
    exact (ih w).2 _ _ (jh w).2
  | pairEq _ _ _ _ _ ih jh kh lh _ =>
    have p := (lh w).2
    rw [rel_sub, pullTerms_one] at p
    exact ⟨⟨ih w, fun _ _ h => jh (w.extend (ih w) h)⟩, (kh w).2, p⟩
  | sndEq _ _ ih jh =>
    refine ⟨(jh w).1, ?_⟩
    rw [rel_sub, pullTerms_one]
    exact (ih w).2.2
  | piBeta _ _ _ _ ih jh =>
    rw [Result, term, beta]
    simp only [good_sub, rel_sub, term_sub, pullTerms_one]
    exact ih (w.extend (jh w).1 (jh w).2)
  | piEta _ ih =>
    refine ⟨(ih w).1, ?_⟩
    intro x y e
    rw [beta]
    simp only [term, term_sub]
    exact (ih w).2 _ _ e
  | fstBeta _ _ _ _ _ _ ih _ => exact ih w
  | sndBeta _ _ _ _ _ _ _ _ ih _ => exact ih w
  | sigmaEta _ ih => exact ⟨(ih w).1, (ih w).2⟩
  | abort h | abortEq h => exact False.elim (w.holds ok h)
  | glue h _ _ _ _ _ ih jh _ | glueEq h _ _ _ _ _ _ ih jh _ _ =>
    simp only [Result, term]
    split
    · exact ih (w.add ‹_›)
    · have cover : _ ∨ _ := w.holds ok h
      exact jh (w.add (cover.resolve_left ‹_›))
  | betaL h _ _ _ _ _ _ ih _ _ =>
    simp only [Result, term, ite_eq_left (w.holds ok h)]
    exact ih (w.add (w.holds ok h))
  | betaR h _ _ _ _ _ _ _ jh ih =>
    simp only [Result, term]
    split
    · exact ih (w.add ⟨‹_›, w.holds ok h⟩)
    · exact jh (w.add (w.holds ok h))
  | eta _ _ ih =>
    simp only [Result, term, ite_self]
    exact ih w
  | extF inc _ _ _ _ ih jh =>
    exact ⟨fun _ h => ok.inclusion inc h,
      fun _ h => ih (w.over h), fun _ h => (jh (w.over h)).2⟩
  | extIntro inc _ _ _ _ _ _ ih jh kh lh
  | extLamEq inc _ _ _ _ _ _ ih jh kh lh =>
    exact ⟨⟨fun _ h => ok.inclusion inc h, fun _ h => ih (w.over h),
      fun _ h => (jh (w.over h)).2⟩,
      fun _ h => (kh (w.over h)).2, fun _ h => (lh (w.ll.over h)).2⟩
  | evalAt _ t h _ ih _ | evalEq _ t h ih =>
    have p := (w.points.atPoint t _).mp (w.holds ok h)
    simp only [Result, good_ps, rel_ps, pull_single]
    exact ⟨(ih w).1.2.1 _ p, (ih w).2.1 _ p⟩
  | boundary _ t h ih =>
    have p := (w.points.atPoint t _).mp (w.holds ok h)
    simp only [Result, term_ps, good_ps, rel_ps, pull_single]
    have q := (ih w).1.2.1 _ ((ih w).1.1 _ p)
    exact ⟨q, q.per.trans ((ih w).2.2 _ p) ((ih w).1.2.2 _ p)⟩
  | extBeta _ _ _ _ _ _ t h _ _ _ ih _ =>
    simp only [Result, term_ps, good_ps, rel_ps, pull_single]
    exact ih (w.over ((w.points.atPoint t _).mp (w.holds ok h)))
  | extEta _ ih =>
    simp only [Result, term, term_ps, pull_weaken]
    exact ⟨(ih w).1, (ih w).2⟩
  | extEq inc _ _ _ _ ih jh =>
    exact congr_ext w (fun _ h => ok.inclusion inc h) (fun _ h => ih (w.over h)) (fun e => jh e)
  | @point n m B Δ a A s t I hs _ e _ ih =>
    have eq : M.eval ρ s = M.eval ρ t := w.holds ok e
    simp only [Result, term_ps, good_ps, rel_ps, pull_single, ← eq]
    have up := w.up (w.points.typed hs)
    have h := w.ctx
    rw [fits_ps, pull_single] at h
    exact ih ⟨up.points, up.faces, h⟩
  | @pointOn n m B Δ a A s t I ψ hs _ u _ e _ ih =>
    have eq : M.eval ρ s = M.eval ρ t := w.holds ok e
    simp only [Result, term_ps, good_ps, rel_ps, pull_single, ← eq]
    have up := w.over ((w.points.atPoint hs ψ).mp (w.holds ok u))
    have h := w.ctx
    rw [fits_ps, pull_single] at h
    exact ih ⟨up.points, up.faces, h⟩
  | star _ f _ ih jh =>
    simp only [Result, term_sub, good_sub, rel_sub]
    apply jh
    refine ⟨w.points, w.faces, over_fits f ?_ _ _ w.ctx⟩
    intro α β h
    rw [pullTerms_one, pullTerms_one]
    exact ⟨h, ih ⟨w.points, w.faces, h⟩⟩

/-- Interpret a whole context even when its last type has no members. -/
theorem context (G : Ground.{v}) (ok : M.Models T) (h : WFContext B Γ)
    (p : M.Assigns B.cube ρ) (q : M.Satisfies ρ B.faces) : Context ρ G Γ := by
  induction Γ with
  | nil => trivial
  | snoc Γ A ih =>
    exact ⟨ih h.openCtx.1, fun _ _ w => sound ok h.openCtx.2 ⟨p, q, w⟩⟩

end
end RSTT.Semantics.Graph
