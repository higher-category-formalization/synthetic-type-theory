import Semantics.Graph.Carrier
import Foundation.RSTT.Simplicial.TriangleRetract

/-!
# Diagram types as actual function spaces and the retraction in RS 3.6

Shape-indexed sections use a separate token per point. Hence every
external diagram has a representative. The internal ordinary λ terms
used in the retraction have already been interpreted by Graph.sound.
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

theorem rel_diagram {D : Shape I} {u v : Obs M G} :
    rel ρ γ (.diagram D A) u v ↔
      ∀ x, M.Contains D x → rel ρ γ A (atPt u x) (atPt v x) := by
  simp only [Ty.diagram, Ty.shapePi, rel, rel_ps, pull_weaken]
  exact ⟨And.left, fun h => ⟨h, fun _ e => False.elim e.2⟩⟩

theorem Good.diagram (h : Good ρ γ γ A) (D : Shape I) : Good ρ γ γ (.diagram D A) := by
  simp only [Ty.diagram, Ty.shapePi, Good, good_ps, pull_weaken]
  exact ⟨fun _ e => False.elim e.2, fun _ _ => h, fun _ e => False.elim e.2⟩

abbrev Points (h : Good ρ γ γ A) (D : Shape I) :=
  (x : Val M.Carrier) → M.Contains D x → Fiber h

variable {D₁ : Shape I} {J : Cube S} {D₂ : Shape J} (h : Good ρ γ γ A)

def unpack (D : Shape I) (v : Fiber (h.diagram D)) : Points h D :=
  fun x p => h.per.element ((rel_diagram.mp (rep v).property) x p)

def code (D : Shape I) (f : Points h D) : Obs M G :=
  sectionVal fun x => if u : M.Contains D x then (rep (f x u)).val else ground G.star

theorem code_at (f : Points h D₁) (x : Val M.Carrier) (u : M.Contains D₁ x) :
    atPt (code h D₁ f) x = (rep (f x u)).val := by
  change (if e : M.Contains D₁ x then (rep (f x e)).val else ground G.star) = _
  rw [dite_eq_left u]

theorem code_valid (D : Shape I) (f : Points h D) : rel ρ γ (.diagram D A) (code h D f) (code h D f) := by
  apply rel_diagram.mpr
  intro x p
  rw [code_at h f x p]
  exact (rep (f x p)).property

def pack (D : Shape I) (f : Points h D) : Fiber (h.diagram D) :=
  (h.diagram D).per.element (code_valid h D f)

theorem pack_unpack (D : Shape I) (v : Fiber (h.diagram D)) :
    pack h D (unpack h D v) = v := by
  apply Eq.trans _ (rep_eq v)
  apply Quotient.sound
  apply rel_diagram.mpr
  intro x p
  rw [code_at h _ x p]
  exact h.per.equal.mp (rep_eq (unpack h D v x p))

theorem unpack_pack (D : Shape I) (f : Points h D) : unpack h D (pack h D f) = f := by
  have q := (h.diagram D).per.equal.mp (rep_eq (pack h D f))
  funext x p
  apply Eq.trans _ (rep_eq (f x p))
  apply Quotient.sound
  have r := rel_diagram.mp q x p
  rw [code_at h f x p] at r
  exact r

variable (ok : M.Models T) (w : Valid B Γ ρ γ γ) (cA : IsType B Γ A)

/-- Transfer a typed arrow between diagrams to a Lean function. -/
def action (f : HasType B Γ a (.arrow (.diagram D₁ A) (.diagram D₂ A)))
    (v : Points (formed ok w cA) D₁) : Points (formed ok w cA) D₂ :=
  unpack (formed ok w cA) D₂ (read ok w (Diagram.form D₁ cA) (Diagram.form D₂ cA)
    f (pack (formed ok w cA) D₁ v))

theorem action_at (f : HasType B Γ a (.arrow (.diagram D₁ A) (.diagram D₂ A)))
    (v : Points (formed ok w cA) D₁) (x : Val M.Carrier) (hx : M.Contains D₂ x) :
    rel ρ γ A (rep (action ok w cA f v x hx)).val
      (atPt (app (term ρ γ a) (code (formed ok w cA) D₁ v)) x) := by
  let r := formed ok w cA
  let u := read ok w (Diagram.form D₁ cA) (Diagram.form D₂ cA) f (pack r D₁ v)
  have t := (r.diagram D₂).per.equal.mp (rep_eq u)
  refine r.per.trans ?_ (rel_diagram.mp t x hx)
  exact r.per.equal.mp (rep_eq (unpack r D₂ u x hx))

theorem action_retract (d : JudgmentalRetract B Γ (.diagram D₁ A) (.diagram D₂ A) a b)
    (v : Points (formed ok w cA) D₁) :
    action ok w cA d.retraction (action ok w cA d.inclusion v) = v := by
  unfold action
  rw [pack_unpack, retraction ok w _ _ d, unpack_pack]

namespace Triangle

open Simplicial Simplicial.TriangleRetract

variable {M : Interpretation.{u} sig} {B : Base theory n} {Γ : Ctx sig n m} {A : Ty sig n m}
  {ρ : M.Env n} {γ : Store M G m} (ok : M.Models theory) (w : Valid B Γ ρ γ γ) (cA : IsType B Γ A)

def inclusion : Points (formed ok w cA) (simplex 2) → Points (formed ok w cA) square :=
  action ok w cA (retract cA).inclusion

def projection : Points (formed ok w cA) square → Points (formed ok w cA) (simplex 2) :=
  action ok w cA (retract cA).retraction

/-- The equation is obtained from the actual internal retraction proof,
including the use of pointOn on the overlap. -/
theorem equation (v : Points (formed ok w cA) (simplex 2)) :
    projection ok w cA (inclusion ok w cA v) = v := action_retract ok w cA (retract cA) v

/-- Check which function the projection denotes. -/
theorem projection_at (v : Points (formed ok w cA) square)
    (x : Val M.Carrier) (p : M.Contains (simplex 2) x) :
    projection ok w cA v x p = v x (ok.inclusion TriangleRetract.inclusion p) := by
  let h := formed ok w cA
  have e := action_at ok w cA (retract cA).retraction v x p
  rw [beta] at e
  simp only [restrict, Tm.openSection, term, term_ps] at e
  change rel ρ γ A _ (atPt (code h square v) x) at e
  rw [code_at h v x (ok.inclusion TriangleRetract.inclusion p)] at e
  exact (rep_eq _).symm.trans ((h.per.equal.mpr e).trans (rep_eq _))

/-- The same case split as the pasted diagram. -/
def fold (ρ : M.Env n) (x : Val M.Carrier) : Val M.Carrier :=
  let p : Point sig (n+1) := .var 0
  if M.test (push ρ x) (le p.fst p.snd) then M.eval (push ρ x) (diag p) else x

theorem fold_member (ok : M.Models theory) (w : Valid B Γ ρ γ γ)
    (wf : WF B.cube B.faces) (x : Val M.Carrier) (p : M.Contains square x) :
    M.Contains (simplex 2) (fold ρ x) := by
  let hp : Typed (B.over square).cube (.var 0) (power 2) := .var 0
  let u := w.over p
  let wf' := (BaseMap.enter (B := B) wf square).wf
  simp only [fold]
  split
  · exact (u.points.atPoint (.pair hp.fst hp.fst) (simplex 2)).mp
      (u.holds ok (diagMember wf' hp))
  · have cover : M.test (push ρ x) (le (Point.var 0).fst (Point.var 0).snd) ∨
        M.test (push ρ x) (le (Point.var 0).snd (Point.var 0).fst) :=
      u.holds ok ⟨wf', leTotal hp.fst hp.snd⟩
    exact (u.points.atPoint hp (simplex 2)).mp (cover.resolve_left ‹_›)

/-- The induced inclusion is precomposition with the fold. -/
theorem inclusion_at (v : Points (formed ok w cA) (simplex 2))
    (x : Val M.Carrier) (p : M.Contains square x) :
    inclusion ok w cA v x p = v (fold ρ x) (fold_member ok w cA.regular.ctx.wf x p) := by
  let h := formed ok w cA
  have e := action_at ok w cA (retract cA).inclusion v x p
  rw [beta] at e
  let k := code h (simplex 2) v
  have step : atPt (term ρ (push γ k) (TriangleRetract.extend (.var 0))) x =
      atPt k (fold ρ x) := by
    change term (push ρ x) (push γ k) (paste _ _) = _
    simp only [paste, term, term_ps, fold]
    split <;> rfl
  rw [step, code_at h v _ (fold_member ok w cA.regular.ctx.wf x p)] at e
  exact (rep_eq _).symm.trans ((h.per.equal.mpr e).trans (rep_eq _))

end Triangle

end
end RSTT.Semantics.Graph
