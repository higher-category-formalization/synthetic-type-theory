import Foundation.RSTT.Tope.Structural

/-!
# From schematic rules to sequents and back

RS v5, §3.1, pp. 12–13. The displayed interval sequents correspond to
inference rules with *proofs* of the instantiated premises as inputs.
The conversions below work for any law and any theory over its signature.
-/
namespace RSTT

variable {S : Signature} {T : Theory S}

/-- Transfer evidence by position along a mapped list. Distinct premises
may become identical after substitution, so the position matters. -/
private def onMappedSlots {α β : Type} (f : α → β) (P : β → Type) :
    {xs : List α} → (∀ x, Slot xs x → P (f x)) → ∀ y, Slot (xs.map f) y → P y
  | [], _, _, i => nomatch i
  | x :: _, ds, _, .here => ds x .here
  | _ :: xs, ds, y, .there i =>
    onMappedSlots f P (xs := xs) (fun x j => ds x (.there j)) y i

namespace Law

/-- The action of a rule at all point substitutions and in every local
tope context. This is the interface of an instance of `Deriv.rule`. -/
def Inference (L : Law S) (T : Theory S) : Type :=
  ∀ {n : Nat} {Ξ : CubeCtx S n} {Φ : TopeCtx S n} {σ : PSub S L.arity n},
    TypedSub L.ctx Ξ σ →
    (∀ p, Slot L.premises p → Deriv T Ξ Φ (p.subst σ)) →
    Deriv T Ξ Φ (L.conclusion.subst σ)

/-- Recover the displayed sequent by taking the identity substitution
and using each assumption at its own slot. -/
def toSequent (L : Law S) (f : L.Inference T) :
    Sequent T L.ctx L.premises L.conclusion := by
  refine ⟨L.inputs, ?_⟩
  rw [← Tope.subst_id L.conclusion]
  refine f (TypedSub.id L.ctx) ?_
  intro p i
  rw [Tope.subst_id]
  exact .hyp i (L.inputs p i.mem)

/-- Instantiate a derived sequent by point substitution followed by
simultaneous cut, without adding a primitive rule to the theory. -/
def toInference (L : Law S) (d : Sequent T L.ctx L.premises L.conclusion) :
    L.Inference T := by
  intro n Ξ Φ σ hσ ds
  exact (d.proof.subst hσ).bind fun q i _ =>
    onMappedSlots (Tope.subst σ) (Deriv T Ξ Φ) (xs := L.premises) ds q i

theorem inference_iff (L : Law S) :
    Nonempty (L.Inference T) ↔ Entails T L.ctx L.premises L.conclusion :=
  ⟨fun h => h.elim fun f => ⟨L.toSequent f⟩,
   fun h => h.elim fun d => ⟨L.toInference d⟩⟩

end Law

/-- Every primitive law is derivable in its displayed context. -/
def Theory.sequent (T : Theory S) (r : T.Rule) :
    Sequent T (T.law r).ctx (T.law r).premises (T.law r).conclusion :=
  (T.law r).toSequent (T := T) (fun h ds => Deriv.rule (T := T) r h ds)

end RSTT
