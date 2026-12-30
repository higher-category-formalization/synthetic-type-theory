import Foundation.RSTT.Tope.Structural

/-!
# Consequence under changes of tope assumptions

At the propositional level it suffices to supply one entailment for each
formula in the source list. Induction on that finite list assembles a proof
for each occurrence, including repetitions, without a choice principle.
-/
namespace RSTT.Entails

variable {S : Signature} {T : Theory S} {n : Nat} {Ξ : CubeCtx S n}
  {Φ Ψ : TopeCtx S n} {p : Tope S n}

/-- RS v5, p. 8. Instantiate the newest point in every hypothesis and the goal. -/
theorem inst {I : Cube S} {s : Point S n} {Φ : TopeCtx S (n+1)} {p : Tope S (n+1)}
    (d : Entails T (Ξ.push I) Φ p) (hs : Typed Ξ s I) :
    Entails T Ξ (TopeCtx.subst (.single s) Φ) (p.inst s) :=
  d.subst (.single hs)

theorem weakenPoint (d : Entails T Ξ Φ p) (I : Cube S) :
    Entails T (Ξ.push I) (TopeCtx.rename Ren.weaken Φ) (p.rename Ren.weaken) :=
  d.rename (.weaken Ξ I)

theorem exchangePoints {I J : Cube S} {Φ : TopeCtx S (n+2)} {p : Tope S (n+2)}
    (d : Entails T ((Ξ.push I).push J) Φ p) :
    Entails T ((Ξ.push J).push I) (TopeCtx.rename Ren.exchange Φ) (p.rename Ren.exchange) :=
  d.rename (.exchange Ξ I J)

theorem contractPoints {I : Cube S} {Φ : TopeCtx S (n+2)} {p : Tope S (n+2)}
    (d : Entails T ((Ξ.push I).push I) Φ p) :
    Entails T (Ξ.push I) (TopeCtx.rename Ren.contract Φ) (p.rename Ren.contract) :=
  d.rename (.contract Ξ I)

private theorem replacement (h : ∀ q ∈ Φ, Entails T Ξ Ψ q) :
    Nonempty (Deriv.Replacement T Ξ Φ Ψ) := by
  induction Φ with
  | nil => exact ⟨fun _ i _ => nomatch i⟩
  | cons q Φ ih =>
    obtain ⟨head⟩ := h q (.head _)
    obtain ⟨tail⟩ := ih (fun r i => h r (.tail _ i))
    exact ⟨fun _ i hr => match i with
      | .here => head.proof
      | .there j => tail _ j hr⟩

/-- Simultaneous cut. Target formation is required even when Φ is empty. -/
theorem bind (d : Entails T Ξ Φ p) (wf : WF Ξ Ψ)
    (h : ∀ q ∈ Φ, Entails T Ξ Ψ q) : Entails T Ξ Ψ p := by
  obtain ⟨a⟩ := d
  obtain ⟨f⟩ := replacement h
  exact ⟨⟨wf, a.proof.bind f⟩⟩

/-- Weakening along list inclusion permits reordering and repeated assumptions. -/
theorem of_subset (d : Entails T Ξ Φ p) (wf : WF Ξ Ψ) (sub : Φ ⊆ Ψ) :
    Entails T Ξ Ψ p :=
  d.bind wf fun _ i => hyp wf (sub i)

/-- The propositional judgment depends only on which hypotheses occur. -/
theorem iff_of_mem_iff (h : ∀ q, q ∈ Φ ↔ q ∈ Ψ) :
    Entails T Ξ Φ p ↔ Entails T Ξ Ψ p := by
  constructor
  · intro d
    exact d.of_subset (fun q i => d.regular.1 q ((h q).mpr i))
      (fun {_} i => (h _).mp i)
  · intro d
    exact d.of_subset (fun q i => d.regular.1 q ((h q).mp i))
      (fun {_} i => (h _).mpr i)

/-- The tope-level version of the context calculations in RS v5, p. 9. -/
theorem top_cons_iff : Entails T Ξ (.top :: Φ) p ↔ Entails T Ξ Φ p := by
  constructor
  · intro d
    have wf := d.regular.1.tail
    refine d.bind wf ?_
    intro r i
    rcases List.mem_cons.mp i with rfl | j
    · exact ⟨⟨wf, .truth⟩⟩
    · exact hyp wf j
  · exact fun d => d.weaken .top

/-- Replace a conjunction assumption by its two factors, or vice versa.
Formation of both factors follows from the source sequent in each direction. -/
theorem conj_cons_iff {q r : Tope S n} :
    Entails T Ξ (.conj p q :: Φ) r ↔ Entails T Ξ (p :: q :: Φ) r := by
  constructor
  · intro d
    have h := d.regular.1
    cases h.head with
    | conj hp hq =>
      have wf := (h.tail.cons hq).cons hp
      refine d.bind wf ?_
      intro s i
      rcases List.mem_cons.mp i with rfl | j
      · exact ⟨⟨wf, .conj (.hyp .here hp) (.hyp (.there .here) hq)⟩⟩
      · exact hyp wf (.tail _ (.tail _ j))
  · intro d
    have h := d.regular.1
    have hpq : Form Ξ (.conj p q) := .conj h.head h.tail.head
    have wf := h.tail.tail.cons hpq
    refine d.bind wf ?_
    intro s i
    rcases List.mem_cons.mp i with rfl | j
    · exact ⟨⟨wf, .left (.hyp .here hpq)⟩⟩
    rcases List.mem_cons.mp j with rfl | k
    · exact ⟨⟨wf, .right (.hyp .here hpq)⟩⟩
    · exact hyp wf (.tail _ k)

end RSTT.Entails
