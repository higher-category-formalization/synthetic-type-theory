import FlatParameters.LimitSpace

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Limits
open Script Sorting

def literalType (n : Nat) := withDiagram n piT fun a b j t _ x u =>
  orth a b j (constrained t x u)
theorem literalConv : Conv (limitType 0).read (literalType 0).read := by
  iterate 7 apply Conv.bind (Conv.refl _)
  refine byTop ?_ ?_ rfl rfl
  · exact .bind (.refl _) (.bind (.refl _) .beta)
  · exact .bind (.refl _) (.bind (.refl _) .beta)

theorem literalSort : Every .empty (literalType 0).read (.univ 1) :=
  verified (t := literalType 0) (a := U 1) 80 (by unfold derivable; decide +kernel)

theorem literalTyped (Γ : Env) : Judges Γ limit (literalType 0).read :=
  (limitTyped Γ).conv (literalSort.closed 0 Γ) literalConv

def atHorn := Expr.two .app (evaluate limit (TT.horn 0) (TT.simplex 0)) (TT.incl 0)
open TT.Form in
def law := all (U 0) fun t => arr (TT.segal t)
  (all (U 0) fun x => all (arr x t) fun u =>
    TT.segal (Form.sum t fun y => all x fun i => eq y (app u i)))

theorem atHornTyped (Γ : Env) : Judges Γ atHorn (law 0) := by
  have h : Judges Γ (TT.horn 0) univ := closed (TT.checked 85 rfl) Γ
  have t : Judges Γ (TT.simplex 0) univ := closed (TT.checked 75 rfl) Γ
  have j : Judges Γ (TT.incl 0) ((TT.horn 0).fn (TT.simplex 0)) := closed (TT.checked 85 rfl) Γ
  exact (((literalTyped Γ).app h).app t).app j

end Limits
end RSTT.FlatParameters.Derivation
