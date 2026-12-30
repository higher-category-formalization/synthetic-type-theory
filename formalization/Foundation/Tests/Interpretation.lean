import Foundation
import Foundation.RSTT.Models.Examples
import Foundation.RSTT.Models.Horns
import Foundation.RSTT.Models.Separation

/-! The interval symbols and the strict interval axioms are independent inputs. -/

namespace Tests.Interpretation

open RSTT RSTT.Simplicial

/-- Both endpoints denote the unique element. -/
private def singleton : RSTT.Interpretation sig where
  Carrier := Unit
  sort _ _ := True
  const _ := ()
  sorted _ := trivial
  rel _ _ _ := True

private theorem noLaws : singleton.Models (Theory.empty sig) :=
  fun r => Empty.elim r

example : ¬ Entails (Theory.empty sig) CubeCtx.empty [.eq zero one] .bot := by
  intro d
  refine noLaws.entails (ρ := Fin.elim0) d (fun i => Fin.elim0 i) ?_
  intro p hp
  cases List.mem_singleton.mp hp
  exact Eq.refl _

example : Entails theory CubeCtx.empty [.eq zero one] .bot :=
  ⟨⟨WF.single (.eq typedZero typedOne), distinct (.hyp .here (.eq typedZero typedOne))⟩⟩

/-- Read the lower-bound inclusion as an ordinary inequality in a finite chain. -/
private def aboveZero : Shape interval :=
  ⟨le zero (.var 0), leForm typedZero (.var 0)⟩

example (n : Nat) (x : Fin (n + 2)) : 0 ≤ x := by
  have inc : Shape.Inclusion theory (.full interval) aboveZero :=
    ⟨lower (x := .var 0) (.var 0)⟩
  have hx : (chain n).Contains (.full interval) (.atom x) := ⟨.atom trivial, True.intro⟩
  exact ((chain_models n).inclusion inc hx).2

end Tests.Interpretation
