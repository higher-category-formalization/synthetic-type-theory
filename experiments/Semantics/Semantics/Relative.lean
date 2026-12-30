import Foundation.RSTT.Ordinary
import Foundation.RSTT.Models.Shapes
import Foundation.RSTT.Models.Chain
import Foundation.RSTT.Simplicial.LowDim

/-!
# A set-valued interpretation with two checks on the derivation

The domain is a tree of values. Extension values store *all* members of a
shape, even those which are not denoted by points of the ambient syntax.
Substitution is proved on raw expressions first. The soundness argument
then uses the actual derivation tree, checking its fragment separately.
-/

namespace RSTT.Semantics.Relative
open RSTT.Ordinary RSTT.Interpretation

universe u v w
variable {S : Signature} {T : Theory S} {M : Interpretation.{u} S}
  {n m k l i j : Nat} {I : Cube S}

noncomputable section
open Classical

/-- The current ordinary core has a unit constant and no unit η.
Choose a pointed set, including the option of an actual singleton. -/
structure Ground where
  carrier : Type v
  star : carrier

inductive Value (M : Interpretation S) (G : Ground) where
  | ground : G.carrier → Value M G
  | pair : Value M G → Value M G → Value M G
  | refl : Value M G → Value M G
  | constant : Value M G → Value M G
  | sectionVal {I : Cube S} (ψ : Shape I) :
      ((x : Val M.Carrier) → M.Contains ψ x → Value M G) → Value M G

variable {G : Ground.{v}}

def Value.left : Value M G → Value M G
  | .pair a _ => a
  | _ => .ground G.star

def Value.right : Value M G → Value M G
  | .pair _ b => b
  | _ => .ground G.star

/-- The restricted interpretation of ordinary Π stores a single result. -/
def Value.output : Value M G → Value M G
  | .constant b => b
  | _ => .ground G.star

def Value.atPoint (f : Value M G) (x : Val M.Carrier) : Value M G :=
  match f with
  | .sectionVal ψ b => if h : M.Contains ψ x then b x h else .ground G.star
  | _ => .ground G.star

theorem section_beta {ψ : Shape I} {x : Val M.Carrier} (h : M.Contains ψ x)
    (b : (x : Val M.Carrier) → M.Contains ψ x → Value M G) :
    (Value.sectionVal ψ b).atPoint x = b x h := by
  simp only [Value.atPoint, dite_eq_left h]

def push {α : Type w} (r : Fin n → α) (x : α) : Fin (n+1) → α := Fin.cases x r
def tail {α : Type w} (r : Fin (n+1) → α) : Fin n → α := fun i => r i.succ

theorem push_tail {α : Type w} (r : Fin (n+1) → α) : push (tail r) (r 0) = r := by
  funext i
  cases i using Fin.cases <;> rfl

@[simp] theorem pull_weaken (ρ : M.Env n) (x : Val M.Carrier) :
    M.pull (push ρ x) .weaken = ρ := rfl

@[simp] theorem pull_lift (ρ : M.Env k) (σ : PSub S n k) (x : Val M.Carrier) :
    M.pull (push ρ x) (.lift σ) = push (M.pull ρ σ) x := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact M.eval_subst _ .weaken (σ i)

@[simp] theorem pull_single (ρ : M.Env n) (s : Point S n) :
    M.pull ρ (.single s) = push ρ (M.eval ρ s) := by
  funext i
  cases i using Fin.cases <;> rfl

abbrev Store (M : Interpretation S) (G : Ground) (m : Nat) := Fin m → Value M G

/-- Operations outside the fragment have explicit fallback values. -/
def term {n m : Nat} (ρ : M.Env n) (γ : Store M G m) : Tm S n m → Value M G
  | .var i => γ i
  | .unit | .abort | .lam _ => .ground G.star
  | .app f _ => (term ρ γ f).output
  | .j _ d => .constant (.constant (term ρ γ d))
  | .refl t => .refl (term ρ γ t)
  | .pair a b => .pair (term ρ γ a) (term ρ γ b)
  | .fst w => (term ρ γ w).left
  | .snd w => (term ρ γ w).right
  | .glue p _ a b => if M.test ρ p then term ρ γ a else term ρ γ b
  | .extLam ψ b => .sectionVal ψ fun x _ => term (push ρ x) γ b
  | .eval f s => (term ρ γ f).atPoint (M.eval ρ s)

/-- Subsets of the value tree. The first clause of the extension
predicate states that the value is a section with precisely this domain. -/
def member {n m : Nat} (ρ : M.Env n) (γ : Store M G m) : Ty S n m → Value M G → Prop
  | .unit, v => ∃ x, v = .ground x
  | .pi A P, v => v = .constant v.output ∧ ∀ x, member ρ γ A x → member ρ (push γ x) P v.output
  | .path A a b, v => member ρ γ A (term ρ γ a) ∧ term ρ γ a = term ρ γ b ∧
      v = .refl (term ρ γ a)
  | .sigma A P, v => v = .pair v.left v.right ∧ member ρ γ A v.left ∧
      member ρ (push γ v.left) P v.right
  | .ext φ ψ A a, f =>
      f = .sectionVal ψ (fun x _ => f.atPoint x) ∧
      (∀ x, M.Contains ψ x → member (push ρ x) γ A (f.atPoint x)) ∧
      (∀ x, M.Contains φ x → M.Contains ψ x ∧ f.atPoint x = term (push ρ x) γ a)

def fits {m : Nat} (ρ : M.Env n) (γ : Store M G m) : Ctx S n m → Prop
  | .nil => True
  | .snoc Γ A => fits ρ (tail γ) Γ ∧ member ρ (tail γ) A (γ 0)

theorem term_ps {n m k : Nat} (ρ : M.Env k) (σ : PSub S n k) (γ : Store M G m) (a : Tm S n m) :
    term ρ γ (a.ps σ) = term (M.pull ρ σ) γ a :=
  match a with
  | .var .. | .unit | .j .. | .abort | .lam .. | .app .. | .pair .. | .fst .. | .snd ..
  | .refl .. | .glue .. | .eval .. | .extLam .. => by
    simp only [Tm.ps, term, eval_subst, test_subst, pull_lift, term_ps]

theorem member_ps {n m k : Nat} (ρ : M.Env k) (σ : PSub S n k) (γ : Store M G m) (A : Ty S n m)
    (v : Value M G) :
    member ρ γ (A.ps σ) v = member (M.pull ρ σ) γ A v :=
  match A with
  | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.ps, member, term_ps, pull_lift, member_ps]

theorem fits_ps (ρ : M.Env k) (σ : PSub S n k) (γ : Store M G m) (Γ : Ctx S n m) :
    fits ρ γ (Γ.ps σ) = fits (M.pull ρ σ) γ Γ := by
  induction Γ <;> simp only [Ctx.ps, fits, member_ps, *]

def pullTerms (ρ : M.Env n) (γ : Store M G l) (σ : TSub S n m l) : Store M G m :=
  fun i => term ρ γ (σ i)

@[simp] theorem pullTerms_weaken (ρ : M.Env n) (γ : Store M G l) (σ : TSub S n m l)
    (x : Val M.Carrier) :
    pullTerms (push ρ x) γ (TSub.ps .weaken σ) = pullTerms ρ γ σ :=
  funext fun i => term_ps _ .weaken γ (σ i)

theorem term_ren {n m l : Nat} (ρ : M.Env n) (γ : Store M G l) (r : Fin m → Fin l) (a : Tm S n m) :
    term ρ γ (a.ren r) = term ρ (γ ∘ r) a :=
  match a with
  | .var .. | .unit | .j .. | .abort | .lam .. | .app .. | .pair .. | .fst .. | .snd ..
  | .refl .. | .glue .. | .eval .. | .extLam .. => by
    simp only [Tm.ren, term, Function.comp_apply, term_ren]

@[simp] theorem pullTerms_lift (ρ : M.Env n) (γ : Store M G l) (σ : TSub S n m l)
    (v : Value M G) :
    pullTerms ρ (push γ v) (TSub.lift σ) = push (pullTerms ρ γ σ) v := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact term_ren ρ (push γ v) Fin.succ (σ i)

@[simp] theorem pullTerms_one (ρ : M.Env n) (γ : Store M G m) (a : Tm S n m) :
    pullTerms ρ γ (TSub.one a) = push γ (term ρ γ a) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem term_sub {n m l : Nat} (ρ : M.Env n) (γ : Store M G l) (σ : TSub S n m l) (a : Tm S n m) :
    term ρ γ (a.sub σ) = term ρ (pullTerms ρ γ σ) a :=
  match a with
  | .var .. | .unit | .j .. | .abort | .lam .. | .app .. | .pair .. | .fst .. | .snd ..
  | .refl .. | .glue .. | .eval .. | .extLam .. => by
    simp only [Tm.sub, term, pullTerms_weaken, term_sub] <;> rfl

theorem member_sub {n m l : Nat} (ρ : M.Env n) (γ : Store M G l) (σ : TSub S n m l)
    (A : Ty S n m) (v : Value M G) :
    member ρ γ (A.sub σ) v = member ρ (pullTerms ρ γ σ) A v :=
  match A with
  | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.sub, member, term_sub, pullTerms_lift, pullTerms_weaken, member_sub]

variable {B : Base T n} {Γ : Ctx S n m} {ρ : M.Env n} {γ : Store M G m}
  {z : Judgment S n m}

theorem lookup (h : fits ρ γ Γ) (x : Fin m) :
    member ρ γ (Γ.lookup x) (γ x) := by
  induction Γ with
  | nil => exact Fin.elim0 x
  | snoc Γ A ih =>
    cases x using Fin.cases with
    | zero =>
      change member _ _ (A.sub TSub.shift) _
      rw [member_sub]
      exact h.2
    | succ i =>
      change member _ _ ((Γ.lookup i).sub TSub.shift) _
      rw [member_sub]
      exact ih h.1 i

/-- The suffix in (*) is genuinely dependent. At each new declaration
we reindex its predicate, keeping the value of the last variable. -/
theorem over_fits {Θ : Ctx S n l} {X : Ctx S n k} {Y : Ctx S n j}
    {σ : TSub S n m l} {f : TSub S n k j} (d : Over Γ Θ σ X Y f)
    (h : ∀ δ : Store M G l, fits ρ δ Θ → fits ρ (pullTerms ρ δ σ) Γ)
    (δ : Store M G j) (w : fits ρ δ Y) : fits ρ (pullTerms ρ δ f) X := by
  induction d with
  | nil => exact h _ w
  | snoc d A ih =>
    obtain ⟨hw, ha⟩ := w
    rw [member_sub] at ha
    rw [← push_tail δ, pullTerms_lift]
    exact ⟨ih _ hw, ha⟩

structure Valid (B : Base T n) (Γ : Ctx S n m) (ρ : M.Env n) (γ : Store M G m) : Prop where
  points : M.Assigns B.cube ρ
  faces : M.Satisfies ρ B.faces
  ctx : fits ρ γ Γ

theorem Valid.holds (w : Valid B Γ ρ γ) (ok : M.Models T) {p : Tope S n}
    (d : Holds B p) : M.test ρ p :=
  ok.sound d.proof w.points w.faces

theorem Valid.add (w : Valid B Γ ρ γ) {p : Tope S n} (h : M.test ρ p) :
    Valid (B.add p) Γ ρ γ :=
  ⟨w.points, w.faces.cons h, w.ctx⟩

theorem Valid.up (w : Valid B Γ ρ γ) {x : Val M.Carrier} (h : M.Sorted I x) :
    Valid (B.up I) (Γ.ps .weaken) (push ρ x) γ := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact h
    | succ i => exact w.points i
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (M.test_subst _ _ _).mpr (w.faces q hq)
  · rw [fits_ps, pull_weaken]
    exact w.ctx

theorem Valid.over (w : Valid B Γ ρ γ) {ψ : Shape I} {x : Val M.Carrier}
    (h : M.Contains ψ x) : Valid (B.over ψ) (Γ.ps .weaken) (push ρ x) γ :=
  (w.up h.1).add ((M.test_subst _ _ _).mpr h.2)

/-- (2.2), including the telescope and type comparison. The equation
on points is only required on the face in question. -/
theorem point_agreement {s t : Point S n} (ok : M.Models T) (e : Holds B (.eq s t))
    (p : M.Assigns B.cube ρ) (h : M.Satisfies ρ B.faces)
    (γ : Store M G m) (Δ : Ctx S (n+1) m) (A : Ty S (n+1) m) (a : Tm S (n+1) m) :
    fits ρ γ (Δ.ps (.single s)) = fits ρ γ (Δ.ps (.single t)) ∧
    member ρ γ (A.ps (.single s)) = member ρ γ (A.ps (.single t)) ∧
    term ρ γ (a.ps (.single s)) = term ρ γ (a.ps (.single t)) := by
  have eq : M.eval ρ s = M.eval ρ t := ok.sound e.proof p h
  refine ⟨?_, funext fun v => ?_, ?_⟩ <;>
    simp only [fits_ps, member_ps, term_ps, pull_single, eq]

/-- Keep the original Π-free scope and a second scope for curried J.
Both inspect every premise of the original proof tree. -/
def Checks (allowJ : Bool) {n m : Nat} {B : Base T n} {Γ : Ctx S n m} {z : Judgment S n m} :
    Derivation B Γ z → Prop
  | .nil _ => True
  | .lam .. | .lamEq .. | .piBeta .. | .piEta .. => False
  | .piF a b | .app a b => allowJ = true ∧ Checks allowJ a ∧ Checks allowJ b
  | .piEq a b c | .appEq a b c | .idElim a b c | .jBeta a b c =>
      allowJ = true ∧ Checks allowJ a ∧ Checks allowJ b ∧ Checks allowJ c
  | .jEq a b c d e =>
      allowJ = true ∧ Checks allowJ a ∧ Checks allowJ b ∧ Checks allowJ c ∧ Checks allowJ d ∧ Checks allowJ e
  | .snoc a b | .sigmaF a b | .conv a b | .tyTrans a b | .trans a b
  | .eqConv a b | .sndEq a b | .star a _ b | .evalAt a _ _ b => Checks allowJ a ∧ Checks allowJ b
  | .unitF a | .var a _ | .unit a | .introId a | .fst a | .snd a | .tyRefl a
  | .tySym a | .refl a | .sym a | .reflEq a | .fstEq a | .sigmaEta a | .abort _ a
  | .abortEq _ a | .eta _ a | .boundary a _ _ | .extEta a | .evalEq a _ _
  | .point _ _ _ a => Checks allowJ a
  | .pointOn _ _ _ _ _ a => Checks allowJ a
  | .pathF a b c | .pathEq a b c | .sigmaEq a b c | .extF _ a b c | .extEq _ a b c =>
      Checks allowJ a ∧ Checks allowJ b ∧ Checks allowJ c
  | .pair a b c d | .fstBeta a b c d | .glue _ a b c d | .betaL _ _ a b c d
  | .betaR _ _ a b c d => Checks allowJ a ∧ Checks allowJ b ∧ Checks allowJ c ∧ Checks allowJ d
  | .sndBeta a b c d e | .pairEq a b c d e | .glueEq _ a b c d e
  | .extIntro _ a b c d e | .extBeta _ a b c d e _ _ | .extLamEq _ a b c d e =>
      Checks allowJ a ∧ Checks allowJ b ∧ Checks allowJ c ∧ Checks allowJ d ∧ Checks allowJ e

abbrev Supported (d : Derivation B Γ z) := Checks false d
abbrev WithJ (d : Derivation B Γ z) := Checks true d

/-- Formation includes both the sort of an identity endpoint and the
boundary typing and inclusion of an extension. -/
def Formed {n m : Nat} (ρ : M.Env n) (γ : Store M G m) : Ty S n m → Prop
  | .unit => True
  | .pi A P => Formed ρ γ A ∧ ∀ v, member ρ γ A v → Formed ρ (push γ v) P
  | .path A a b => Formed ρ γ A ∧ member ρ γ A (term ρ γ a) ∧ member ρ γ A (term ρ γ b)
  | .sigma A P => Formed ρ γ A ∧ ∀ v, member ρ γ A v → Formed ρ (push γ v) P
  | .ext φ ψ A a =>
      (∀ x, M.Contains φ x → M.Contains ψ x) ∧
      (∀ x, M.Contains ψ x → Formed (push ρ x) γ A) ∧
      (∀ x, M.Contains φ x → member (push ρ x) γ A (term (push ρ x) γ a))

def FormedCtx {m : Nat} (ρ : M.Env n) (γ : Store M G m) : Ctx S n m → Prop
  | .nil => True
  | .snoc Γ A => FormedCtx ρ (tail γ) Γ ∧ Formed ρ (tail γ) A

def Result (ρ : M.Env n) (γ : Store M G m) (Γ : Ctx S n m) : Judgment S n m → Prop
  | .ctx => FormedCtx ρ γ Γ
  | .ty A => Formed ρ γ A
  | .tm a A => member ρ γ A (term ρ γ a)
  | .te A C => member ρ γ A = member ρ γ C
  | .eq a b A => term ρ γ a = term ρ γ b ∧ member ρ γ A (term ρ γ a)

/-- A shape-local variant of (2.2) at the semantic level. Given a generic
typing result only over ψ, membership of s suffices for instantiation.
Membership of t follows from equality of the two semantic points. -/
theorem pointOn_sound {Δ : Ctx S (n+1) m} {A : Ty S (n+1) m} {a : Tm S (n+1) m}
    {s t : Point S n} {ψ : Shape I}
    (ok : M.Models T) (hs : Typed B.cube s I) (hψ : Holds B (ψ.atPoint s))
    (e : Holds B (.eq s t))
    (ih : ∀ {ρ' : M.Env (n+1)} {γ' : Store M G m}, Valid (B.over ψ) Δ ρ' γ' →
      member ρ' γ' A (term ρ' γ' a))
    (w : Valid B (Δ.ps (.single s)) ρ γ) :
    Result ρ γ (Δ.ps (.single s))
      (.eq (a.ps (.single s)) (a.ps (.single t)) (A.ps (.single s))) := by
  refine ⟨(point_agreement ok e w.points w.faces γ Δ A a).2.2, ?_⟩
  simp only [member_ps, term_ps, pull_single]
  have up := w.over ((w.points.atPoint hs ψ).mp (w.holds ok hψ))
  have c := w.ctx
  rw [fits_ps, pull_single] at c
  exact ih ⟨up.points, up.faces, c⟩

/-- In discrete fibers y = a and the value of p is reflexivity. Hence a
constant function of two arguments can realize a fully dependent J. -/
theorem j_member {A : Ty S n m} {C : Ty S n (m+2)} {a d : Tm S n m}
    (h : member ρ γ (C.atPath a (.refl a)) (term ρ γ d)) :
    member ρ γ (Ty.jType A a C) (term ρ γ (.j (Ty.jType A a C) d)) := by
  refine ⟨rfl, fun y _ => ⟨rfl, fun p hp => ?_⟩⟩
  have hy : y = term ρ γ a := by
    have e := hp.2.1
    rw [term_sub] at e
    exact e.symm
  have hq : p = term ρ γ (.refl a) := by
    have e := hp.2.2
    rw [term_sub] at e
    exact e
  simp only [Ty.atPath, member_sub, pullTerms_one, pullTerms_lift] at h
  rw [hy, hq]
  exact h

/-- Pointwise soundness for every supported derivation. The only
semantic hypothesis is validity of the additional cube/tope laws. -/
theorem soundFor {allowJ : Bool} (ok : M.Models T) (d : Derivation B Γ z) (hd : Checks allowJ d)
    (w : Valid B Γ ρ γ) : Result ρ γ Γ z := by
  induction d with
  | lam | lamEq | piBeta | piEta => exact False.elim hd
  | piF _ _ ih jh =>
    exact ⟨ih hd.2.1 w, fun x h => jh hd.2.2 (γ := push _ x) ⟨w.points, w.faces, w.ctx, h⟩⟩
  | app _ _ ih jh =>
    simp only [Result, member_sub, pullTerms_one]
    exact (ih hd.2.1 w).2 _ (jh hd.2.2 w)
  | appEq _ _ _ ih jh _ =>
    obtain ⟨e, t⟩ := ih hd.2.1 w
    simp only [Result, member_sub, pullTerms_one]
    exact ⟨congrArg Value.output e, t.2 _ (jh hd.2.2.1 w).2⟩
  | @piEq n m B Γ A C P Q _ _ _ _ ih jh =>
    have e := ih hd.2.2.1 w
    simp only [Result] at e ⊢
    funext v
    simp only [member, ← e]
    congr 1
    refine forall_congr fun x => forall_congr fun h => ?_
    exact congrFun (jh hd.2.2.2 (γ := push _ x) ⟨w.points, w.faces, w.ctx, h⟩) _
  | idElim _ _ _ _ _ ih => exact j_member (ih hd.2.2.2 w)
  | jBeta _ _ _ _ _ ih => exact ⟨rfl, ih hd.2.2.2 w⟩
  | jEq _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨e,t⟩ := ih hd.2.2.2.2.2 w
    exact ⟨congrArg (fun v => Value.constant (.constant v)) e, j_member t⟩
  | nil | unitF => trivial
  | snoc _ _ ih jh =>
    exact ⟨ih hd.1 ⟨w.points, w.faces, w.ctx.1⟩, jh hd.2 ⟨w.points, w.faces, w.ctx.1⟩⟩
  | pathF _ _ _ ih jh kh =>
    exact ⟨ih hd.1 w, jh hd.2.1 w, kh hd.2.2 w⟩
  | sigmaF _ _ ih jh =>
    exact ⟨ih hd.1 w, fun v h => jh hd.2 (γ := push _ v) ⟨w.points, w.faces, w.ctx, h⟩⟩
  | var _ x => exact lookup w.ctx x
  | unit => exact ⟨_, rfl⟩
  | introId _ ih => exact ⟨ih hd w, rfl, rfl⟩
  | pair _ _ _ _ _ _ ih jh =>
    have b := jh hd.2.2.2 w
    simp only [Result, member_sub, pullTerms_one] at b
    exact ⟨rfl, ih hd.2.2.1 w, b⟩
  | fst _ ih => exact (ih hd w).2.1
  | snd _ ih =>
    simp only [Result, member_sub, pullTerms_one]
    exact (ih hd w).2.2
  | conv _ _ ih jh =>
    have e := jh hd.2 w
    simp only [Result] at e ⊢
    rw [← e]
    exact ih hd.1 w
  | tyRefl => rfl
  | tySym _ ih => exact Eq.symm (ih hd w)
  | tyTrans _ _ ih jh => exact Eq.trans (ih hd.1 w) (jh hd.2 w)
  | refl _ ih => exact ⟨rfl, ih hd w⟩
  | sym _ ih =>
    obtain ⟨e, t⟩ := ih hd w
    exact ⟨e.symm, e ▸ t⟩
  | trans _ _ ih jh =>
    obtain ⟨e, t⟩ := ih hd.1 w
    exact ⟨e.trans (jh hd.2 w).1, t⟩
  | pathEq _ _ _ ih jh kh =>
    have e := ih hd.1 w
    have h := (jh hd.2.1 w).1
    have g := (kh hd.2.2 w).1
    simp only [Result] at e ⊢
    funext v
    simp only [member, e, h, g]
  | @sigmaEq n m B Γ A C P Q _ _ _ _ ih jh =>
    have e := ih hd.2.1 w
    simp only [Result] at e ⊢
    funext v
    simp only [member, ← e]
    by_cases h : member ρ γ A v.left
    · have g := jh hd.2.2 (γ := push _ v.left) ⟨w.points, w.faces, w.ctx, h⟩
      simp only [Result] at g
      rw [g]
    · simp only [h, false_and, and_false]
  | eqConv _ _ ih jh =>
    have e := jh hd.2 w
    simp only [Result] at e ⊢
    rw [← e]
    exact ih hd.1 w
  | reflEq _ ih =>
    obtain ⟨e, t⟩ := ih hd w
    exact ⟨congrArg Value.refl e, t, rfl, rfl⟩
  | pairEq _ _ _ _ _ _ _ ih jh _ =>
    obtain ⟨e, x⟩ := ih hd.2.2.1 w
    obtain ⟨f, y⟩ := jh hd.2.2.2.1 w
    rw [member_sub, pullTerms_one] at y
    exact ⟨by simp only [term, e, f], rfl, x, y⟩
  | fstEq _ ih =>
    obtain ⟨e, t⟩ := ih hd w
    exact ⟨congrArg Value.left e, t.2.1⟩
  | sndEq _ _ ih _ =>
    obtain ⟨e, t⟩ := ih hd.1 w
    simp only [Result, member_sub, pullTerms_one]
    exact ⟨congrArg Value.right e, t.2.2⟩
  | fstBeta _ _ _ _ _ _ ih _ => exact ⟨rfl, ih hd.2.2.1 w⟩
  | sndBeta _ _ _ _ _ _ _ _ ih _ => exact ⟨rfl, ih hd.2.2.2.1 w⟩
  | sigmaEta _ ih => exact ⟨(ih hd w).1, ih hd w⟩
  | abort h | abortEq h => exact False.elim (w.holds ok h)
  | glue h _ _ _ _ _ ih jh _ =>
    simp only [Result, term]
    split
    · exact ih hd.2.1 (w.add ‹_›)
    · have cover : _ ∨ _ := w.holds ok h
      exact jh hd.2.2.1 (w.add (cover.resolve_left ‹_›))
  | betaL h _ _ _ _ _ _ ih _ _ =>
    simp only [Result, term, ite_eq_left (w.holds ok h)]
    exact ⟨trivial, ih hd.2.1 (w.add (w.holds ok h))⟩
  | betaR h _ _ _ _ _ _ _ jh ih =>
    simp only [Result, term]
    split
    · exact ih hd.2.2.2 (w.add ⟨‹_›, w.holds ok h⟩)
    · exact ⟨rfl, jh hd.2.2.1 (w.add (w.holds ok h))⟩
  | eta _ _ ih =>
    simp only [Result, term, ite_self]
    exact ⟨trivial, ih hd w⟩
  | glueEq h _ _ _ _ _ _ ih jh _ _ =>
    simp only [Result, term]
    split
    · exact ih hd.2.1 (w.add ‹_›)
    · have cover : _ ∨ _ := w.holds ok h
      exact jh hd.2.2.1 (w.add (cover.resolve_left ‹_›))
  | extF inc _ _ _ _ ih jh =>
    exact ⟨fun _ h => ok.inclusion inc h,
      fun _ h => ih hd.2.1 (w.over h), fun _ h => jh hd.2.2 (w.over h)⟩
  | extIntro inc _ _ _ _ _ _ _ _ ih jh =>
    simp only [Result, term, member]
    refine ⟨?_, ?_, ?_⟩
    · congr 1
      funext x h
      rw [section_beta h]
    · intro x h
      rw [section_beta h]
      exact ih hd.2.2.2.1 (w.over h)
    · intro x h
      rw [section_beta (ok.inclusion inc h)]
      exact ⟨ok.inclusion inc h, (jh hd.2.2.2.2 (w.over h)).1⟩
  | evalAt _ t h _ ih _ =>
    simp only [Result, term, member_ps, pull_single]
    exact (ih hd.1 w).2.1 _ ((w.points.atPoint t _).mp (w.holds ok h))
  | boundary _ t h ih =>
    simp only [Result, term, term_ps, member_ps, pull_single]
    have b := (ih hd w).2.2 _ ((w.points.atPoint t _).mp (w.holds ok h))
    exact ⟨b.2, (ih hd w).2.1 _ b.1⟩
  | extBeta _ _ _ _ _ _ t h _ _ _ ih _ =>
    simp only [Result, term, term_ps, member_ps, pull_single]
    have p := (w.points.atPoint t _).mp (w.holds ok h)
    rw [section_beta p]
    exact ⟨rfl, ih hd.2.2.2.1 (w.over p)⟩
  | extEta _ ih =>
    simp only [Result, term, term_ps, pull_weaken]
    exact ⟨(ih hd w).1, ih hd w⟩
  | extEq _ _ _ _ _ ih jh =>
    simp only [Result]
    funext v
    simp only [member]
    congr 2
    · refine forall_congr fun x => forall_congr fun h => ?_
      exact congrFun (ih hd.2.1 (w.over h)) _
    · refine forall_congr fun x => forall_congr fun h => ?_
      rw [(jh hd.2.2 (w.over h)).1]
  | extLamEq inc _ _ _ _ _ _ _ _ ih jh =>
    simp only [Result, term, member]
    refine ⟨?_, ?_, ?_, ?_⟩
    · congr 1
      funext x h
      exact (ih hd.2.2.2.1 (w.over h)).1
    · congr 1
      funext x h
      rw [section_beta h]
    · intro x h
      rw [section_beta h]
      exact (ih hd.2.2.2.1 (w.over h)).2
    · intro x h
      rw [section_beta (ok.inclusion inc h)]
      exact ⟨ok.inclusion inc h, (jh hd.2.2.2.2 (w.over h)).1⟩
  | @evalEq n m B Γ I φ ψ A a f g s _ t h ih =>
    obtain ⟨e, v⟩ := ih hd w
    simp only [Result, term, member_ps, pull_single]
    exact ⟨congrArg (fun f : Value M G => f.atPoint (M.eval ρ s)) e,
      v.2.1 _ ((w.points.atPoint t _).mp (w.holds ok h))⟩
  | @point n m B Δ a A s t I hs _ e _ ih =>
    refine ⟨(point_agreement ok e w.points w.faces γ Δ A a).2.2, ?_⟩
    simp only [member_ps, term_ps, pull_single]
    have up := w.up (w.points.typed hs)
    have c := w.ctx
    rw [fits_ps, pull_single] at c
    exact ih hd ⟨up.points, up.faces, c⟩
  | @pointOn n m B Δ a A s t I ψ hs _ u _ e _ ih =>
    exact pointOn_sound (Δ := Δ) (a := a) (A := A) ok hs u e (fun h => ih hd h) w
  | star _ f _ ih jh =>
    simp only [Result, term_sub, member_sub]
    apply jh hd.2
    refine ⟨w.points, w.faces, over_fits f ?_ _ w.ctx⟩
    intro δ h
    rw [pullTerms_one]
    exact ⟨h, ih hd.1 ⟨w.points, w.faces, h⟩⟩

/-- The original fragment excludes ordinary Π anywhere in a derivation. -/
theorem sound (ok : M.Models T) (d : Derivation B Γ z) (hd : Supported d)
    (w : Valid B Γ ρ γ) : Result ρ γ Γ z := soundFor ok d hd w

/-- The larger fragment admits ordinary Π formation and application and
the three curried J rules. There is no arbitrary ordinary abstraction. -/
theorem soundJ (ok : M.Models T) (d : Derivation B Γ z) (hd : WithJ d)
    (w : Valid B Γ ρ γ) : Result ρ γ Γ z := soundFor ok d hd w

namespace Separation
open RSTT.Simplicial

def base : Base theory 0 := ⟨CubeCtx.empty, []⟩
def edge {n : Nat} (m : Nat) : Ty sig n m := .ext boundary₁ (.full interval) .unit .unit
def context : Ctx sig 0 1 := .snoc .nil (edge 0)

private def edgeCtx {n : Nat} (U : Base theory n) (w : WF U.cube U.faces) :
    WFContext U (.snoc .nil (edge 0)) :=
  .snoc (.nil w) (.extF (.toFull _) (.nil w)
    (.unitF (.nil (BaseMap.enter (B := U) w _).wf))
    (.unit (.nil (BaseMap.enter (B := U) w _).wf)))

def generic : HasType base context (.var 0) (edge 1) :=
  .var (edgeCtx base WF.nil) 0

def constant : HasType base context (.extLam (.full interval) .unit) (edge 1) :=
  let full := edgeCtx (base.over (.full interval)) (BaseMap.enter (B := base) WF.nil _).wf
  let bd := edgeCtx (base.over boundary₁) (BaseMap.enter (B := base) WF.nil _).wf
  .extIntro (.toFull _) (edgeCtx base WF.nil) (.unitF full) (.unit bd) (.unit full)
    (.refl (.unit bd))

private theorem checkedCtx {n : Nat} (U : Base theory n) (w : WF U.cube U.faces) :
    Supported (edgeCtx U w) :=
  ⟨trivial, trivial, trivial, trivial⟩

/-- Both sides have derivations in the fragment being separated. -/
theorem typed : Supported generic ∧ Supported constant := by
  exact ⟨checkedCtx base WF.nil, checkedCtx base WF.nil,
    checkedCtx (base.over (.full interval)) (BaseMap.enter (B := base) WF.nil _).wf,
    checkedCtx (base.over boundary₁) (BaseMap.enter (B := base) WF.nil _).wf,
    checkedCtx (base.over (.full interval)) (BaseMap.enter (B := base) WF.nil _).wf,
    checkedCtx (base.over boundary₁) (BaseMap.enter (B := base) WF.nil _).wf⟩

private abbrev two : Ground := ⟨Bool, false⟩
private abbrev V := Value (chain 1) two

private def varying (x : Val (chain 1).Carrier)
    (_ : (chain 1).Contains (.full interval) x) : V :=
  if (chain 1).Contains boundary₁ x then .ground false else .ground true

private def assignment : Store (chain 1) two 1 :=
  fun _ => .sectionVal (.full interval) varying

private theorem valid : Valid base context Fin.elim0 assignment := by
  refine ⟨fun i => Fin.elim0 i, ?_, trivial, ?_⟩
  · intro p hp
    cases hp
  change member _ _ (.ext boundary₁ (.full interval) .unit .unit)
    (Value.sectionVal (.full interval) varying)
  rw [member]
  refine ⟨?_, ?_, ?_⟩
  · congr 1
    funext x h
    rw [section_beta h]
  · intro x h
    rw [section_beta h, member, varying]
    split <;> exact ⟨_, rfl⟩
  · intro x h
    have full : (chain 1).Contains (.full interval) x := ⟨h.1, trivial⟩
    rw [section_beta full, varying, ite_eq_left h]
    exact ⟨full, rfl⟩

/-- The boundary equations alone cannot make the generic section
judgmentally constant. The middle value of a three-element chain
distinguishes it from the constant section. -/
theorem not_constant (d : TmEq base context (.var 0)
    (.extLam (.full interval) .unit) (edge 1)) : ¬ Supported d := by
  intro hd
  have eq := (sound (chain_models 1) d hd valid).1
  let x : Val (chain 1).Carrier := .atom (1 : Fin 3)
  have h : (chain 1).Contains (.full interval) x := ⟨.atom trivial, trivial⟩
  have hn : ¬ (chain 1).Contains boundary₁ x := by
    rintro ⟨_, e | e⟩ <;> cases e
  have r := congrArg (fun v : V => v.atPoint x) eq
  change (Value.sectionVal (.full interval) varying).atPoint x =
    (Value.sectionVal (.full interval) (fun _ _ => .ground false) : V).atPoint x at r
  rw [section_beta h, section_beta h, varying, ite_eq_right hn] at r
  cases r

end Separation

end
end RSTT.Semantics.Relative
