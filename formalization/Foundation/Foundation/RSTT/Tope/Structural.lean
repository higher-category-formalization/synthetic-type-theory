import Foundation.RSTT.Tope.Action

/-!
# Structural rules for tope hypotheses

The two traversals below distinguish changes of occurrence from replacing
hypotheses by proofs. In a disjunction branch the new assumption stays put.
To pass a replacement proof under that assumption we first need weakening,
which is why relabeling precedes simultaneous cut.
-/
namespace RSTT

/-- A map of hypothesis occurrences preserving the formula at each slot. -/
abbrev Relabel {α : Type} (Φ Ψ : List α) := ∀ p, Slot Φ p → Slot Ψ p

namespace Relabel
variable {α : Type} {Φ Ψ : List α} {p q : α}

def lift (f : Relabel Φ Ψ) (q : α) : Relabel (q :: Φ) (q :: Ψ)
  | _, .here => .here
  | _, .there i => .there (f _ i)

def exchange : Relabel (p :: q :: Φ) (q :: p :: Φ)
  | _, .here => .there .here
  | _, .there .here => .here
  | _, .there (.there i) => .there (.there i)

def contract : Relabel (p :: p :: Φ) (p :: Φ)
  | _, .here => .here
  | _, .there i => i

end Relabel

variable {S : Signature} {T : Theory S} {n : Nat} {Ξ : CubeCtx S n}
  {Φ Ψ : TopeCtx S n} {p q r : Tope S n}

namespace Deriv

/-- Change the occurrences cited at hypothesis leaves. -/
def relabel {Φ Ψ : TopeCtx S n} {p : Tope S n} (d : Deriv T Ξ Φ p) (f : Relabel Φ Ψ) :
    Deriv T Ξ Ψ p :=
  match d with
  | .hyp i hp => .hyp (f _ i) hp
  | .truth => .truth
  | .absurd a hp => .absurd (a.relabel f) hp
  | .conj a b => .conj (a.relabel f) (b.relabel f)
  | .left a => .left (a.relabel f)
  | .right a => .right (a.relabel f)
  | .inl a hq => .inl (a.relabel f) hq
  | .inr hp b => .inr hp (b.relabel f)
  | .casesOr a b c =>
    .casesOr (a.relabel f) (b.relabel (f.lift _)) (c.relabel (f.lift _))
  | .refl ht => .refl ht
  | .symm a => .symm (a.relabel f)
  | .trans a b => .trans (a.relabel f) (b.relabel f)
  | .substEq hs ht a hp b => .substEq hs ht (a.relabel f) hp (b.relabel f)
  | .unit ht => .unit ht
  | .betaFst hs ht => .betaFst hs ht
  | .betaSnd hs ht => .betaSnd hs ht
  | .eta ht => .eta ht
  | .rule a fit ds => .rule a fit (fun q i => (ds q i).relabel f)

def weaken (d : Deriv T Ξ Φ p) (q : Tope S n) : Deriv T Ξ (q :: Φ) p :=
  d.relabel (fun _ i => .there i)

def exchange (d : Deriv T Ξ (p :: q :: Φ) r) : Deriv T Ξ (q :: p :: Φ) r :=
  d.relabel Relabel.exchange

def contract (d : Deriv T Ξ (p :: p :: Φ) r) : Deriv T Ξ (p :: Φ) r :=
  d.relabel Relabel.contract

/-- Give a proof for each well-formed hypothesis at its specified slot. -/
abbrev Replacement (T : Theory S) (Ξ : CubeCtx S n) (Φ Ψ : TopeCtx S n) :=
  ∀ p, Slot Φ p → Form Ξ p → Deriv T Ξ Ψ p

def Replacement.lift (f : Replacement T Ξ Φ Ψ) (p : Tope S n) :
    Replacement T Ξ (p :: Φ) (p :: Ψ)
  | _, .here, hp => .hyp .here hp
  | _, .there i, hq => (f _ i hq).weaken p

/-- Simultaneous cut. The rule case also replaces assumptions in every
derivation supplied as a premise to an additional law. -/
def bind {Φ Ψ : TopeCtx S n} {p : Tope S n}
    (d : Deriv T Ξ Φ p) (f : Replacement T Ξ Φ Ψ) : Deriv T Ξ Ψ p :=
  match d with
  | .hyp i hp => f _ i hp
  | .truth => .truth
  | .absurd a hp => .absurd (a.bind f) hp
  | .conj a b => .conj (a.bind f) (b.bind f)
  | .left a => .left (a.bind f)
  | .right a => .right (a.bind f)
  | .inl a hq => .inl (a.bind f) hq
  | .inr hp b => .inr hp (b.bind f)
  | .casesOr a b c =>
    .casesOr (a.bind f) (b.bind (f.lift _)) (c.bind (f.lift _))
  | .refl ht => .refl ht
  | .symm a => .symm (a.bind f)
  | .trans a b => .trans (a.bind f) (b.bind f)
  | .substEq hs ht a hp b => .substEq hs ht (a.bind f) hp (b.bind f)
  | .unit ht => .unit ht
  | .betaFst hs ht => .betaFst hs ht
  | .betaSnd hs ht => .betaSnd hs ht
  | .eta ht => .eta ht
  | .rule a fit ds => .rule a fit (fun q i => (ds q i).bind f)

def cut (d : Deriv T Ξ Φ p) (e : Deriv T Ξ (p :: Φ) q) : Deriv T Ξ Φ q :=
  e.bind fun _ i h => match i with
    | .here => d
    | .there j => .hyp j h

/-- Use a single-hypothesis implication in any ambient tope context. -/
def applyTo (e : Deriv T Ξ [p] q) (d : Deriv T Ξ Φ p) : Deriv T Ξ Φ q :=
  e.bind fun _ i _ => match i with
    | .here => d
    | .there j => nomatch j

end Deriv

namespace Sequent

def weaken (d : Sequent T Ξ Φ p) (hq : Form Ξ q) : Sequent T Ξ (q :: Φ) p :=
  ⟨d.context.cons hq, d.proof.weaken q⟩

def exchange (d : Sequent T Ξ (p :: q :: Φ) r) : Sequent T Ξ (q :: p :: Φ) r :=
  ⟨(d.context.tail.tail.cons d.context.head).cons d.context.tail.head, d.proof.exchange⟩

def contract (d : Sequent T Ξ (p :: p :: Φ) r) : Sequent T Ξ (p :: Φ) r :=
  ⟨d.context.tail, d.proof.contract⟩

def cut (d : Sequent T Ξ Φ p) (e : Sequent T Ξ (p :: Φ) q) : Sequent T Ξ Φ q :=
  ⟨d.context, d.proof.cut e.proof⟩

end Sequent

namespace Entails

theorem hyp (h : WF Ξ Φ) (i : p ∈ Φ) : Entails T Ξ Φ p :=
  (Slot.of_mem i).elim fun j => ⟨⟨h, .hyp j (h _ i)⟩⟩

theorem weaken (d : Entails T Ξ Φ p) (hq : Form Ξ q) : Entails T Ξ (q :: Φ) p :=
  d.elim fun e => ⟨e.weaken hq⟩

theorem exchange (d : Entails T Ξ (p :: q :: Φ) r) : Entails T Ξ (q :: p :: Φ) r :=
  d.elim fun e => ⟨e.exchange⟩

theorem contract (d : Entails T Ξ (p :: p :: Φ) r) : Entails T Ξ (p :: Φ) r :=
  d.elim fun e => ⟨e.contract⟩

theorem cut (d : Entails T Ξ Φ p) (e : Entails T Ξ (p :: Φ) q) : Entails T Ξ Φ q :=
  d.elim fun a => e.elim fun b => ⟨a.cut b⟩

end Entails

end RSTT
