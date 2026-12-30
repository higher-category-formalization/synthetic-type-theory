import OpenReedy.Assignments
import Foundation.RSTT.Ordinary.Declarations

/-!
# Restriction to an earlier list of declarations

Symbol slots are absolute numbers. Scoping here concerns the type
symbols in the raw expressions, including terms in an applied symbol
and the annotation of J. This is a statement about the semantic graph
in a fixed environment. It does not strengthen a source derivation.
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace Scope
variable (k : Nat)
mutual

def term (k : Nat) {n m : Nat} : Tm sig n m → Prop
  | .var _ | .unit | .abort => True
  | .j A d => family k A ∧ term k d
  | .refl a | .fst a | .snd a | .eval a _ => term k a
  | .glue _ _ a b | .app a b | .pair a b => term k a ∧ term k b
  | .lam b => term k b
  | .extLam _ b => term k b

def family (k : Nat) {n m : Nat} : Ty sig n m → Prop
  | .symbol i _ σ => i < k ∧ ∀ j, term k (σ j)
  | .unit => True
  | .path A a b => family k A ∧ term k a ∧ term k b
  | .pi A P | .sigma A P => family k A ∧ family k P
  | .ext _ _ A a => family k A ∧ term k a

end

def telescope (k : Nat) {n m : Nat} : Ctx sig n m → Prop
  | .nil => True
  | .snoc Γ A => telescope k Γ ∧ family k A

mutual

theorem term_ren {n m l : Nat} (r : Fin m → Fin l) (a : Tm sig n m) :
    term k (a.ren r) ↔ term k a :=
  match a with
  | .var .. | .unit | .abort | .j .. | .refl .. | .fst .. | .snd .. | .eval .. |
    .glue .. | .app .. | .pair .. | .lam .. | .extLam .. => by
    simp only [Tm.ren,term,term_ren,family_ren]

theorem family_ren {n m l : Nat} (r : Fin m → Fin l) (A : Ty sig n m) :
    family k (A.ren r) ↔ family k A :=
  match A with
  | .symbol .. | .unit | .path .. | .pi .. | .sigma .. | .ext .. => by
    simp only [Ty.ren,family,term_ren,family_ren]

end

theorem j {n m : Nat} {A : Ty sig n m} {a d : Tm sig n m} {P : Ty sig n (m+2)}
    (h : term k (.j (.jType A a P) d)) :
    family k A ∧ term k a ∧ family k P ∧ term k d := by
  have u : term k (a.sub TSub.shift) := h.1.2.1.2.1
  rw [← Tm.shift_eq,term_ren] at u
  exact ⟨h.1.1,u,h.1.2.2,h.2⟩

/-- Only symbol occurrences in the expression being read are relevant.
For a term this includes the annotation of J but not an externally
supplied expected type. -/
def subject {n m : Nat} (Γ : Ctx sig n m) : Judgment sig n m → Prop
  | .ctx => telescope k Γ
  | .ty A => family k A
  | .tm a _ => term k a
  | .te .. | .eq .. => True

theorem ofDerivation {L : Profile} {n m : Nat} {D : Base (language L) n} {Γ : Ctx sig n m}
    {z : Judgment sig n m} (d : Derivation D Γ z) : subject L.length Γ z := by
  induction d with
  | snoc _ _ u v => exact ⟨u,v⟩
  | symbolF a _ _ _ _ v => exact ⟨(List.getElem?_eq_some_iff.mp a).choose,v⟩
  | conv _ _ u _ => exact u
  | pathF _ _ _ u v w => exact ⟨u,v,w⟩
  | piF _ _ u v | sigmaF _ _ u v | app _ _ u v => exact ⟨u,v⟩
  | idElim _ _ _ u _ w => exact ⟨u,w⟩
  | introId _ u | fst _ u | snd _ u => exact u
  | lam _ _ _ u => exact u
  | pair _ _ _ _ _ _ u v => exact ⟨u,v⟩
  | glue _ _ _ _ _ _ u v _ => exact ⟨u,v⟩
  | extF _ _ _ _ _ u v => exact ⟨u,v⟩
  | extIntro _ _ _ _ _ _ _ _ _ u _ => exact u
  | evalAt _ _ _ _ u _ => exact u
  | _ => exact True.intro

end Scope

variable {L : Profile} {R : Arity sig} {t : Table.{u} (L ++ [R])}

mutual

theorem Named.restrict {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
    {A T} (x : Named (@t) e A T) (h : Scope.family L.length A) :
    Named (Table.init (@t)) e A T :=
  match x with
  | .unit => .unit
  | .symbol a p v =>
    Named.fromEntry (Table.old h.1 a) rfl p (fun j => (v j).restrict (h.2 j))
  | .path a l r => .path (a.restrict h.1) (l.restrict h.2.1) (r.restrict h.2.2)
  | .pi a b => .pi (a.restrict h.1) (b.restrict h.2)
  | .sigma a b => .sigma (a.restrict h.1) (b.restrict h.2)
  | .ext i a v => .ext i (a.restrict h.1) (v.restrict h.2)
termination_by structural x

theorem Eval.restrict {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
    {a v} (x : Eval (@t) e a v) (h : Scope.term L.length a) :
    Eval (Table.init (@t)) e a v :=
  match x with
  | .var e i => .var e i
  | .unit e => .unit e
  | .refl z => .refl (z.restrict h)
  | .elim f z b l =>
    let p := Scope.j _ h
    .elim (f.restrict p.1) (z.restrict p.2.1) (b.restrict p.2.2.1) (l.restrict p.2.2.2)
  | .lam b => .lam (b.restrict h)
  | .app f z => .app (f.restrict h.1) (z.restrict h.2)
  | .pair a b => .pair (a.restrict h.1) (b.restrict h.2)
  | .fst z => .fst (z.restrict h)
  | .snd z => .snd (z.restrict h)
  | .extLam i b a => .extLam i b (a.restrict h)
  | .eval i u d f => .eval i u d (f.restrict h)
  | .void e w T => .void e w T
  | .glue b l r => .glue b (l.restrict h.1) (r.restrict h.2)
termination_by structural x

end

variable {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}

theorem Built.restrict {Γ : Ctx sig n m} (x : Built (@t) B Γ e) (h : Scope.telescope L.length Γ) :
    Built (Table.init (@t)) B Γ e := by
  induction x with
  | nil => exact .nil
  | snoc _ d ih => exact .snoc (ih h.1) (d.restrict h.2)

theorem Named.prefix_iff {A T} (t : Table.{u} (L ++ [R])) (h : Scope.family L.length A) :
    Named (@t) e A T ↔ Named (Table.init (@t)) e A T :=
  ⟨fun x => x.restrict h, fun x => x.weaken (Table.init_extends (@t))⟩

theorem Eval.prefix_iff {a v} (t : Table.{u} (L ++ [R])) (h : Scope.term L.length a) :
    Eval (@t) e a v ↔ Eval (Table.init (@t)) e a v :=
  ⟨fun x => x.restrict h, fun x => x.weaken (Table.init_extends (@t))⟩

theorem Admissible.init (x : Admissible (@t))
    (scope : ∀ {i : Nat} {Q : Arity sig}, L[i]? = some Q → Scope.telescope L.length Q.tel) :
    Admissible (Table.init (@t)) := by
  intro i Q a
  exact (x (Table.keep R a)).restrict (scope a)

/-- A valid prefix suffices to reconstruct admissibility after restriction.
This uses only well-formedness of its argument telescopes. -/
theorem Admissible.prefix (x : Admissible (@t)) (v : (language L).Valid) :
    Admissible (Table.init (@t)) :=
  Admissible.init (@x) (fun a => Scope.ofDerivation (L := L) (v.lookup a))

section Generic

variable {K : Profile} {s : Table.{u} K} {s' : Table.{u} L} {Y : Double.{u}}
  {f : Env B m Y} {Γ : Ctx sig n m} {H : Language sig} {D : Base H n}

/-- Generic environments are unique in a fixed typed context. The
ambient language only supplies a typing witness to compare names. -/
theorem Built.unique (a : Built (@s) B Γ e) (b : Built (@s) B Γ f)
    (h : WF B.cube B.faces) (w : WFContext D Γ) : X = Y ∧ HEq e f := by
  induction a generalizing Y with
  | nil =>
    cases b
    exact ⟨rfl,HEq.rfl⟩
  | snoc _ x ih =>
    obtain ⟨v,j⟩ := w.openCtx
    cases b with
    | snoc r y =>
      obtain ⟨rfl,p⟩ := ih r v
      obtain rfl := eq_of_heq p
      cases x.agree y h j
      exact ⟨rfl,HEq.rfl⟩

theorem Built.compatible (a : Built (@s) B Γ e) (b : Built (@s') B Γ f)
    (g : Table.Extends (@s) (@s')) (h : WF B.cube B.faces) (w : WFContext D Γ) :
    X = Y ∧ HEq e f :=
  (a.weaken g).unique b h w

end Generic

end
end RSTT.Simplicial.Split.Open
