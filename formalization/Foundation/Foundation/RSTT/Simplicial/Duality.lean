import Foundation.RSTT.Simplicial.Rules

/-!
# Duality for the strict interval

Riehl–Shulman, Remark 3.1. This external transformation of syntax fixes
the cube context, exchanges the endpoints and reverses the order relation.
It preserves the order of components of a pair and the order of hypotheses.
-/

namespace RSTT.Simplicial.Dual

variable {n m : Nat} {Ξ : CubeCtx sig n} {Φ : TopeCtx sig n}

def point : Point sig n → Point sig n
  | .var i => .var i
  | .unit => .unit
  | .pair x y => .pair (point x) (point y)
  | .fst x => .fst (point x)
  | .snd y => .snd (point y)
  | .const Endpt.zero => one
  | .const Endpt.one => zero

def tope : Tope sig n → Tope sig n
  | .top => .top
  | .bot => .bot
  | .conj p q => .conj (tope p) (tope q)
  | .disj p q => .disj (tope p) (tope q)
  | .eq x y => .eq (point x) (point y)
  | .rel r x y => .rel r (point y) (point x)

@[simp] theorem point_twice (x : Point sig n) : point (point x) = x := by
  induction x with
  | const c => cases c <;> rfl
  | _ => simp [point, *]

@[simp] theorem tope_twice (p : Tope sig n) : tope (tope p) = p := by
  induction p <;> simp [tope, *]

@[simp] theorem context_twice (Φ : TopeCtx sig n) : (Φ.map tope).map tope = Φ := by
  induction Φ <;> simp [*]

theorem typed {x : Point sig n} {I : Cube sig} (h : Typed Ξ x I) :
    Typed Ξ (point x) I := by
  induction h with
  | var i => exact .var i
  | unit => exact .unit
  | pair _ _ hp hq => exact .pair hp hq
  | fst _ h => exact .fst h
  | snd _ h => exact .snd h
  | const c =>
    cases c
    · exact typedOne
    · exact typedZero

theorem form {p : Tope sig n} (h : Form Ξ p) : Form Ξ (tope p) := by
  induction h with
  | top => exact .top
  | bot => exact .bot
  | conj _ _ hp hq => exact .conj hp hq
  | disj _ _ hp hq => exact .disj hp hq
  | eq hx hy => exact .eq (typed hx) (typed hy)
  | rel r hx hy => exact .rel r (typed hy) (typed hx)

theorem wf (h : WF Ξ Φ) : WF Ξ (Φ.map tope) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact form (h q hq)

theorem point_subst (x : Point sig n) (σ : PSub sig n m) :
    point (x.subst σ) = (point x).subst (point ∘ σ) := by
  induction x with
  | const c => cases c <;> rfl
  | _ => simp [point, Point.subst, *]

theorem tope_subst (p : Tope sig n) (σ : PSub sig n m) :
    tope (p.subst σ) = (tope p).subst (point ∘ σ) := by
  induction p <;> simp [tope, Tope.subst, point_subst, *]

theorem point_rename (x : Point sig n) (r : Ren n m) :
    point (x.rename r) = (point x).rename r :=
  point_subst x (.ofRen r)

theorem tope_rename (p : Tope sig n) (r : Ren n m) :
    tope (p.rename r) = (tope p).rename r :=
  tope_subst p (.ofRen r)

theorem tope_inst (p : Tope sig (n+1)) (x : Point sig n) :
    tope (p.inst x) = (tope p).inst (point x) := by
  have e : point ∘ PSub.single x = PSub.single (point x) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [Tope.inst, tope_subst, e, Tope.inst]

/- Reversing the order exchanges the bounds and reverses the order of
premises in transitivity and antisymmetry. Equality keeps its arguments
in place, so the distinctness rule needs symmetry. -/
private def rule (r : Rule) {σ : PSub sig r.law.arity n} (h : TypedSub r.law.ctx Ξ σ)
    (ds : ∀ p, Slot r.law.premises p → Deriv theory Ξ Φ (tope (p.subst σ))) :
    Deriv theory Ξ Φ (tope (r.law.conclusion.subst σ)) := by
  cases r with
  | refl => exact leRefl (typed (h (0 : Fin 1)))
  | trans => exact leTrans (ds _ (.there .here)) (ds _ .here)
  | antisymm => exact leAntisymm (ds _ (.there .here)) (ds _ .here)
  | total => exact leTotal (typed (h (1 : Fin 2))) (typed (h (0 : Fin 2)))
  | lower => exact upper (typed (h (0 : Fin 1)))
  | upper => exact lower (typed (h (0 : Fin 1)))
  | distinct => exact distinct (.symm (ds _ .here))

/-- Transform an arbitrary proof tree into a proof of the dual sequent. -/
def deriv {Φ : TopeCtx sig n} {p : Tope sig n} :
    Deriv theory Ξ Φ p → Deriv theory Ξ (Φ.map tope) (tope p)
  | .hyp hp f => .hyp (hp.map tope) (form f)
  | .truth => .truth
  | .absurd d f => .absurd (deriv d) (form f)
  | .conj d e => .conj (deriv d) (deriv e)
  | .left d => .left (deriv d)
  | .right d => .right (deriv d)
  | .inl d f => .inl (deriv d) (form f)
  | .inr f d => .inr (form f) (deriv d)
  | .casesOr d e f => .casesOr (deriv d) (deriv e) (deriv f)
  | .refl h => .refl (typed h)
  | .symm d => .symm (deriv d)
  | .trans d e => .trans (deriv d) (deriv e)
  | .substEq hx hy d fp e => by
    rw [tope_inst]
    refine .substEq (typed hx) (typed hy) (deriv d) (form fp) ?_
    simpa only [tope_inst] using deriv e
  | .unit h => .unit (typed h)
  | .betaFst hx hy => .betaFst (typed hx) (typed hy)
  | .betaSnd hx hy => .betaSnd (typed hx) (typed hy)
  | .eta h => .eta (typed h)
  | .rule r h ds => rule r h fun p hp => deriv (ds p hp)

variable {p : Tope sig n}

def sequent (d : Sequent theory Ξ Φ p) : Sequent theory Ξ (Φ.map tope) (tope p) :=
  ⟨wf d.context, deriv d.proof⟩

theorem entails (h : Entails theory Ξ Φ p) : Entails theory Ξ (Φ.map tope) (tope p) := by
  obtain ⟨d⟩ := h
  exact ⟨sequent d⟩

/-- Duality is involutive on syntax, hence an equivalence on entailment.
No equality between the proof trees of a sequent and its double dual is needed. -/
theorem entails_iff : Entails theory Ξ (Φ.map tope) (tope p) ↔ Entails theory Ξ Φ p := by
  constructor
  · intro h
    simpa only [context_twice, tope_twice] using entails h
  · exact entails

end RSTT.Simplicial.Dual
