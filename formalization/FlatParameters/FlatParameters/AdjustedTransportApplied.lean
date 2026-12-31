import FlatParameters.AdjustedTransportSquare
import FlatParameters.TriangleAssemblyReduction

/-! Substitute the base point and height simultaneously. The comparison at the top is
the chosen transport path, so this substitution requires no judgmental endpoint laws. -/
namespace RSTT.FlatParameters.Derivation.AdjustedTransport.Normal
open TT
open Triangle39 (base)
open Transpose (add)
open TriangleAssembly (conditionAt requirement atValue sub_bottom sub_diagonal sub_step sub_H
  sub_over sub_left sub_final)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def actual (n : Nat) := conditionAt (X n) (A n) (W n) (Z n) (T n)
def args (x a w z i u : Expr) :=
  add (add (add (add (add (add (fun _ => .univ 0) x) a) w) z) i) u

theorem sub_conditionAt (s : Sub) (x a w z i : Expr) :
    sub s (conditionAt x a w z i) =
      conditionAt (sub s x) (sub s a) (sub s w) (sub s z) (sub s i) := by
  simp only [conditionAt,requirement,atValue,GlueSquares.sub_cond,sub,sub_bottom,sub_diagonal,
    sub_step,sub_H,sub_over,sub_left,sub_final,Triangle39.sub_shift,RelativeGluing.sub_Product]

variable {Γ : Env} {x a u w z i : Expr}

theorem valid (h₁ : Judges Γ x (.univ 1)) (h₂ : Judges Γ a ((base x).fn (.univ 0)))
    (h₃ : Judges Γ u (Categories.four (base x) a))
    (h₄ : Judges Γ w (Categories.coherent (base x) a))
    (h₅ : Judges Γ z x) (h₆ : Judges Γ i (.basic .interval)) :
    SubOK context Γ (args x a w z i u) := by
  unfold context parameters fourth third second first args
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    rw [facts,SmallNames.sub_four,baseAt,Triangle39.sub_base]
    exact h₃)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ h₆
  refine @Transpose.extend _ _ _ _ .plain _ ?_ h₅
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    rw [choicesAt,Glue36.Applied.subCoherent,baseAt,Triangle39.sub_base]
    exact h₄)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    rw [familyAt,sub_fn,baseAt,Triangle39.sub_base]
    exact h₂)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ h₁
  intro n t ρ h
  cases h.1

theorem shiftActual : (actual 5).wk 0 = actual 6 := by
  rw [wk_subst,actual,sub_conditionAt]
  rfl

theorem applyTo (c : Conv (target 5) (actual 5)) : TriangleAssembly.ComponentRule := by
  intro Γ x a u w z i h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨_,p⟩ := reached
  have e := convWk c
  rw [shiftActual] at e
  have q := p.conv (TriangleAssembly.conditionAtTyped hx ha hw hz ht) e
  have h := q.replace (valid h₁ h₂ h₃ h₄ h₅ h₆)
  rw [sub_conditionAt] at h
  exact ⟨_,h⟩

end RSTT.FlatParameters.Derivation.AdjustedTransport.Normal
