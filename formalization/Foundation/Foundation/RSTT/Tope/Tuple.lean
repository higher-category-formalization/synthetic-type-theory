import Foundation.RSTT.Tope.Transport
import Foundation.RSTT.Tope.Consequence

/-!
# Tupling the last two cube variables

The tuple notation of RS §3.2 moves between two independent point variables
and a single variable in their product. The composites below witness this
change of context by the equality topes of Figure 2, including in the
presence of arbitrarily many earlier declarations.
-/
namespace RSTT

variable {S : Signature} {n : Nat}

namespace PSub

/-- Replace a product variable by the pair of the two newest variables.
The second component has index zero. -/
def pairVars : PSub S (n+1) (n+2) :=
  Fin.cases (.pair (.var 1) (.var 0)) (fun i => .var i.succ.succ)

/-- Replace the two variables by projections of one product variable. -/
def projectVar : PSub S (n+2) (n+1) :=
  Fin.cases (.snd (.var 0)) (Fin.cases (.fst (.var 0)) (fun i => .var i.succ))

end PSub

theorem TypedSub.pairVars (Ξ : CubeCtx S n) (I J : Cube S) :
    TypedSub (Ξ.push (.prod I J)) ((Ξ.push I).push J) PSub.pairVars := by
  intro i
  cases i using Fin.cases with
  | zero => exact .pair (.var 1) (.var 0)
  | succ i => exact .var i.succ.succ

theorem TypedSub.projectVar (Ξ : CubeCtx S n) (I J : Cube S) :
    TypedSub ((Ξ.push I).push J) (Ξ.push (.prod I J)) PSub.projectVar := by
  intro i
  cases i using Fin.cases with
  | zero => exact .snd (.var 0)
  | succ i =>
    cases i using Fin.cases with
    | zero => exact .fst (.var 0)
    | succ i => exact .var i.succ

namespace Deriv
variable {T : Theory S} {Ξ : CubeCtx S n} {I J K : Cube S}

/-- On the single product variable the composite is pairing after projections. -/
def pairVars_projectVar {Φ : TopeCtx S (n+1)} (i : Fin (n+1)) :
    Deriv T (Ξ.push (.prod I J)) Φ (.eq (PSub.comp PSub.pairVars PSub.projectVar i) (.var i)) := by
  cases i using Fin.cases with
  | zero => exact .symm (.eta (.var 0))
  | succ i => exact .refl (.var i.succ)

/-- On the two separate variables the composite gives the two β topes. -/
def projectVar_pairVars {Φ : TopeCtx S (n+2)} (i : Fin (n+2)) :
    Deriv T ((Ξ.push I).push J) Φ (.eq (PSub.comp PSub.projectVar PSub.pairVars i) (.var i)) := by
  cases i using Fin.cases with
  | zero => exact .betaSnd (.var 1) (.var 0)
  | succ i =>
    cases i using Fin.cases with
    | zero => exact .betaFst (.var 1) (.var 0)
    | succ i => exact .refl (.var i.succ.succ)

/-- The η comparison extends to any typed point over the product context. -/
def tupleEta {Φ : TopeCtx S (n+1)} {p : Point S (n+1)}
    (hp : Typed (Ξ.push (.prod I J)) p K) :
    Deriv T (Ξ.push (.prod I J)) Φ (.eq ((p.subst .pairVars).subst .projectVar) p) := by
  have d := substCongr (T := T) (Φ := Φ) (τ := Point.var) hp
    ((TypedSub.pairVars Ξ I J).comp (.projectVar Ξ I J)) pairVars_projectVar
  rw [Point.subst_id] at d
  rw [Point.subst_comp]
  exact d

/-- The β comparisons extend to any typed point over the two variables. -/
def tupleBeta {Φ : TopeCtx S (n+2)} {p : Point S (n+2)}
    (hp : Typed ((Ξ.push I).push J) p K) :
    Deriv T ((Ξ.push I).push J) Φ (.eq ((p.subst .projectVar).subst .pairVars) p) := by
  have d := substCongr (T := T) (Φ := Φ) (τ := Point.var) hp
    ((TypedSub.projectVar Ξ I J).comp (.pairVars Ξ I J)) projectVar_pairVars
  rw [Point.subst_id] at d
  rw [Point.subst_comp]
  exact d

end Deriv

namespace Entails

variable {T : Theory S} {Ξ : CubeCtx S n} {I J : Cube S}

/-- Reindexing reflects a well-formed sequent if there is a return
substitution whose composite agrees with each variable in the original
context. The agreement is a family of equality topes. To come back we
transport all the hypotheses backwards, then the conclusion forwards. -/
theorem subst_iff_of_leftInverse {m : Nat} {Υ : CubeCtx S m} {σ : PSub S n m} {τ : PSub S m n}
    {Φ : TopeCtx S n} {p : Tope S n} (hΦ : WF Ξ Φ) (hp : Form Ξ p)
    (hσ : TypedSub Ξ Υ σ) (hτ : TypedSub Υ Ξ τ)
    (eqs : ∀ i, Deriv T Ξ Φ (.eq (PSub.comp σ τ i) (.var i))) :
    Entails T Ξ Φ p ↔ Entails T Υ (TopeCtx.subst σ Φ) (p.subst σ) := by
  refine ⟨fun d => d.subst hσ, fun d => ?_⟩
  have back := d.subst hτ
  rw [TopeCtx.subst_comp, Tope.subst_comp] at back
  have inputs : ∀ q ∈ TopeCtx.subst (PSub.comp σ τ) Φ, Entails T Ξ Φ q := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    obtain ⟨j⟩ := Slot.of_mem hr
    have a : Deriv T Ξ Φ (r.subst Point.var) := by
      rw [Tope.subst_id]
      exact .hyp j (hΦ r hr)
    exact ⟨⟨hΦ, Deriv.transport (hΦ r hr) (.id Ξ) (fun i => (eqs i).symm) a⟩⟩
  obtain ⟨e⟩ := back.bind hΦ inputs
  have out := Deriv.transport hp (hσ.comp hτ) (τ := Point.var) eqs e.proof
  rw [Tope.subst_id] at out
  exact ⟨⟨hΦ, out⟩⟩

/-- Unpack the product variable into two variables. -/
theorem pairVars_iff {Φ : TopeCtx S (n+1)} {p : Tope S (n+1)}
    (hΦ : WF (Ξ.push (.prod I J)) Φ) (hp : Form (Ξ.push (.prod I J)) p) :
    Entails T (Ξ.push (.prod I J)) Φ p ↔
      Entails T ((Ξ.push I).push J) (TopeCtx.subst .pairVars Φ) (p.subst .pairVars) :=
  subst_iff_of_leftInverse hΦ hp (.pairVars Ξ I J) (.projectVar Ξ I J) Deriv.pairVars_projectVar

/-- Pack the two newest variables into a product. -/
theorem projectVar_iff {Φ : TopeCtx S (n+2)} {p : Tope S (n+2)}
    (hΦ : WF ((Ξ.push I).push J) Φ) (hp : Form ((Ξ.push I).push J) p) :
    Entails T ((Ξ.push I).push J) Φ p ↔
      Entails T (Ξ.push (.prod I J)) (TopeCtx.subst .projectVar Φ) (p.subst .projectVar) :=
  subst_iff_of_leftInverse hΦ hp (.projectVar Ξ I J) (.pairVars Ξ I J) Deriv.projectVar_pairVars

end Entails
end RSTT
