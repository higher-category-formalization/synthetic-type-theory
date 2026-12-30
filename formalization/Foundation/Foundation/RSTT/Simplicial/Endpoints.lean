import Foundation.RSTT.Simplicial.LowDim
import Foundation.RSTT.Tope.Transport

/-!
# The two endpoints of the interval

RS v5, §3.2, pp. 15–16. At the tope layer, a judgment on the boundary
of Δ¹ amounts to two judgments in the empty cube context.
-/
namespace RSTT.Simplicial.Endpoints

def initial : Shape interval := ⟨.eq zero (.var 0), .eq typedZero (.var 0)⟩
def terminal : Shape interval := ⟨.eq (.var 0) one, .eq (.var 0) typedOne⟩

theorem union : initial.union terminal = boundary₁ := rfl

def disjoint : Shape.Same theory (initial.inter terminal) (Shape.empty interval) := by
  let d := (Shape.Inclusion.refl (T := theory) (initial.inter terminal)).proof
  exact ⟨⟨distinct (.trans d.left d.right)⟩, .ofEmpty _⟩

private abbrev ctx := CubeCtx.single interval

/-- Substitution discharges an endpoint hypothesis by reflexivity.
In the other direction, weaken the closed proof and transport it back
to the variable using the endpoint hypothesis. -/
private theorem endpoint_iff (E A : Shape interval) (c : Endpt)
    (hc : Deriv theory CubeCtx.empty [] (E.atPoint (.const c)))
    (e : Deriv theory ctx [E.pred] (.eq (.const c) (.var 0))) :
    Entails theory ctx [E.pred] A.pred ↔
      Entails theory CubeCtx.empty [] (A.atPoint (.const c)) := by
  constructor
  · rintro ⟨d⟩
    have h : Typed CubeCtx.empty (.const c) interval := Typed.const (S := sig) c
    exact ⟨⟨WF.nil, (d.proof.subst (.singleton h)).applyTo hc⟩⟩
  · rintro ⟨d⟩
    have hw : TypedSub CubeCtx.empty ctx Fin.elim0 := fun i => Fin.elim0 i
    have h := d.proof.subst hw
    rw [Shape.atPoint_subst] at h
    have ht : Typed ctx (.const c) interval := Typed.const (S := sig) c
    refine ⟨⟨WF.single E.form, ?_⟩⟩
    rw [← A.atPoint_var]
    exact Deriv.transport (τ := fun _ => .var 0) A.form (.singleton ht)
      (fun _ => e) (h.weaken E.pred)

theorem initial_iff (A : Shape interval) :
    Entails theory ctx [initial.pred] A.pred ↔
      Entails theory CubeCtx.empty [] (A.atPoint zero) :=
  endpoint_iff initial A .zero (.refl typedZero) (.hyp .here initial.form)

theorem terminal_iff (A : Shape interval) :
    Entails theory ctx [terminal.pred] A.pred ↔
      Entails theory CubeCtx.empty [] (A.atPoint one) :=
  endpoint_iff terminal A .one (.refl typedOne) (.symm (.hyp .here terminal.form))

theorem boundary_iff (A : Shape interval) :
    Entails theory ctx [boundary₁.pred] A.pred ↔
      Entails theory CubeCtx.empty [] (A.atPoint zero) ∧
      Entails theory CubeCtx.empty [] (A.atPoint one) := by
  rw [← initial_iff A, ← terminal_iff A]
  constructor
  · rintro ⟨d⟩
    let i := Shape.Inclusion.unionLeft (T := theory) initial terminal
    let j := Shape.Inclusion.unionRight (T := theory) initial terminal
    exact ⟨⟨⟨WF.single initial.form, d.proof.applyTo i.proof⟩⟩,
           ⟨⟨WF.single terminal.form, d.proof.applyTo j.proof⟩⟩⟩
  · rintro ⟨⟨i⟩, ⟨j⟩⟩
    exact (Shape.Inclusion.fromUnion (T := theory) (A := initial) (B := terminal)
      (C := A) ⟨i.proof⟩ ⟨j.proof⟩).entails

end RSTT.Simplicial.Endpoints
