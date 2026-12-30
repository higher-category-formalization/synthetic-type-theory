import FlatParameters.RhoSource

/-! Inspect the actual map at a triangle H : Δ² → Σ X A. -/

open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open TT.Form TT.Induction Disjunction Horn Promotion Promotion.Geometry
open Promotion.Rho Promotion.Rho.Literal
set_option maxRecDepth 32000
set_option maxHeartbeats 6800000

namespace SourceExamples

def first := lam TT.simplex fun z => fst (app H z)
def second := lam I fun i => lam I fun j => lam (le j i) fun r =>
  snd (app H (TT.triangleAt i j r))
def d := Triangular.familyOn Squares.A first
def expanded := pair Family.boundary first (app (Faces.R d) second)

example : Conv (app through H 6) (expanded 6) :=
  .trans .beta (.trans (.two (.refl _) .beta) (.trans .beta
    (.pack (.refl _) .fst (.two (.trans (.two (.refl _) .fst) .beta) .snd))))
example : Conv (app direct H 6) (compose I H TT.edge01 6) := .beta
example (Γ : Env) (n : Nat) :
    Judges (Squares.stage Γ n) (direct 5)
      (arr (arr TT.simplex (Form.sum Squares.X (app Squares.A)))
        (arr I (Form.sum Squares.X (app Squares.A))) 5) :=
  directTyped Γ n

def full (n : Nat) := hypotheses n (Expr.subst 0 (witness n)
  (Literal.relative n (arr TT.simplex Family.whole) Family.boundary Family.arrows
    through Family.edge (lam Literal.source fun h => compose I h TT.edge01) (free 5) Family.isLocal 6))

example (Γ : Env) : Judges Γ (derivation 0) (full 0) := restrict0 Γ
example (Γ : Env) : Judges Γ (derivation 1) (full 1) := restrict1 Γ

end SourceExamples
