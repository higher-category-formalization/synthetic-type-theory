import FlatParameters.RhoOrdinaryRestriction

/-! Reconstruct the ordinary horn restriction and the fixed-edge comparison. -/
open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT.Form TT.Induction Disjunction Horn Promotion Promotion.Geometry
open Promotion.Rho Promotion.Rho.Pullback Promotion.Rho.Outer
open Squares (X A stage)
set_option maxRecDepth 33000
set_option maxHeartbeats 8800000

namespace RestrictionExamples

def total := Form.sum X (app A)
def edge := arr I total
def incoming := arr TT.simplex total
def outgoing := Form.sum edge fun f => Form.sum edge fun g => eq (app f lo) (app g lo)
def destination := Form.sum Family.triangles fun t =>
  Form.sum outgoing fun h => eq (app Ordinary.toBase h) (app Standard.res t)
def start := lam destination fun z => app (lam outgoing fst) (fst (snd z))
def source := lam incoming fun f => compose I f TT.edge01
def rule (n : Nat) := all edge fun m => arr (app Family.isLocal m)
  (isEquiv (Literal.fixedAt incoming source m) (Literal.fixedAt destination start m)
    (Ordinary.Seam.restriction n m))
example (Γ : Env) : Judges Γ (Ordinary.derivation 0) (hypotheses 0 (rule 0 5)) :=
  Ordinary.promote0 Γ
example (Γ : Env) : Judges Γ (Ordinary.derivation 1) (hypotheses 1 (rule 1 5)) :=
  Ordinary.promote1 Γ

open Ordinary.Seam.Reinsert.Square (changed old triangleLaw)
def commute (n : Nat) := all edge fun m => all (Literal.fixedAt incoming source m) fun z =>
  eq (app (changed n m) (app (Ordinary.Seam.restriction n m) z)) (app (old n m) z)
example (Γ : Env) : Judges (stage Γ 0) (triangleLaw 0) (commute 0 5) :=
  Ordinary.Seam.Reinsert.Square.Slots.triangleTyped0 Γ
example (Γ : Env) : Judges (stage Γ 1) (triangleLaw 1) (commute 1 5) :=
  Ordinary.Seam.Reinsert.Square.Slots.triangleTyped1 Γ

end RestrictionExamples
