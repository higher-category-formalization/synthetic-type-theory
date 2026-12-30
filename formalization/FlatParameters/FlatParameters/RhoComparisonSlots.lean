import FlatParameters.RhoTransferData

/-! Open context for the restriction square and the cancellation argument. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

open Squares (X A stage)
open Pullback.Standard (frame res)
open Literal (H Δ)

namespace Reinsert
open Pullback.Standard (displayed displayedTotal forget forgetEdge)

namespace Square
open Family (arrows)

namespace Slots
open Transpose (add)
open Pullback.Standard.Variables (checkAfter)
def op := free 0
def a := free 1
def b := free 2
def y := free 3
def u := free 4
def l := free 5
def d := free 6
def e := free 7
def t := free 8
def s := free 9
def f := free 10
def g := free 11
def i := free 12
def j := free 13
def p := free 14
def q := free 15
def v := free 16
def z := free 17
def w := free 18
def first (m : Form) := Literal.fixedAt a d m
def second (m : Form) := Literal.fixedAt b e m
def last (m : Form) := Literal.fixedAt y t m
def actual (n : Nat) (m : Form) := Literal.onPaths n a b l f e d p m
def mapped (n : Nat) (m : Form) := Literal.onPaths n b y l g t e q m
def previous (n : Nat) (m : Form) :=
  compose (first m) (Literal.onPaths n u y l j t s z m) (Literal.onPaths n a u l i s d v m)
def diagram (n : Nat) := all l fun m => all (first m) fun r =>
  eq (app (mapped n m) (app (actual n m) r)) (app (previous n m) r)
def compares (n : Nat) := all l fun m => isEquiv (second m) (last m) (mapped n m)
def given (n : Nat) := all l fun m => arr (app w m) (isEquiv (first m) (last m) (previous n m))
def concludes (n : Nat) := all l fun m => arr (app w m) (isEquiv (first m) (second m) (actual n m))
def context (n : Nat) := ([
  arr l (U 0) 18, Pullback.Standard.Use.commute u j t s 17, Pullback.Standard.Use.commute a i s d 16, Pullback.Standard.Use.commute b g t e 15,
  Pullback.Standard.Use.commute a f e d 14, arr u y 13, arr a u 12, arr b y 11, arr a b 10, arr u l 9,
  arr y l 8, arr b l 7, arr a l 6, U n 5, U n 4, U n 3, U n 2, U n 1, (Cancel.result n).read] :
  List Expr).foldr (fun z val => Scope.bind val z) Scope.empty
def extendContext (n : Nat) := (((context n).bind (compares n 19)).bind (given n 20)).bind (diagram n 21)
def cancelAt (n : Nat) := lam l fun m => lam (app w m) fun e =>
  three (six op (first m) (second m) (last m) (actual n m) (mapped n m) (previous n m))
    (app (free 19) m) (two (free 20) m e) (app (free 21) m)
def args (n : Nat) :=
  let group0 := add (add (add (fun _ => .univ 0) (Cancel.term n)) (Literal.source 5)) (space 5)
  let group1 := add (add (add group0 (Pullback.Standard.target 5)) (Family.boundary 5)) (arrows 5)
  let group2 := add (add (add group1 (Literal.direct 5)) (front 5)) (Pullback.Standard.bottom 5)
  let group3 := add (add (add group2 (Family.edge 5)) (Seam.rho n 5)) (across n 5)
  let group4 := add (add (add group3 (Literal.through 5)) (Pullback.Standard.toPullback n 5)) (firstPath 5)
  let group5 := add (add (add group4 (overArrow n 5)) (Literal.witness n)) (Pullback.Standard.trivial 5)
  add group5 (Family.isLocal 5)

variable (Γ : Env) (n : Nat)
theorem assignment (hn : n = 0 ∨ n = 1)
    (b₀ : Judges (stage Γ n) (space 5) (.univ n))
    (h : Judges (stage Γ n) (horns 5) (.univ n))
    (y₀ : Judges (stage Γ n) (Pullback.Standard.target 5) (.univ n))
    (t₀ : Judges (stage Γ n) (Pullback.Standard.bottom 5) (arr Pullback.Standard.target arrows 5))
    (f₀ : Judges (stage Γ n) (Seam.rho n 5) (arr Literal.source space 5))
    (g₀ : Judges (stage Γ n) (across n 5) (arr space Pullback.Standard.target 5))
    (j₀ : Judges (stage Γ n) (Pullback.Standard.toPullback n 5) (arr Family.boundary Pullback.Standard.target 5))
    (p₀ : Judges (stage Γ n) (firstPath 5) (retained n 5))
    (q₀ : Judges (stage Γ n) (overArrow n 5) (overSpec n 5))
    (v₀ : Judges (stage Γ n) (Literal.witness n) (Literal.compatibility 5))
    (z₀ : Judges (stage Γ n) (Pullback.Standard.trivial 5) (Pullback.Standard.η n 5)) :
    SubOK (context n).env (stage Γ n) (args n) := by
  unfold context args
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Family.predTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine Literal.castType z₀ ?_
    rcases hn with rfl|rfl <;> decide +kernel)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact v₀)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine Literal.castType q₀ ?_
    rcases hn with rfl|rfl <;> decide +kernel)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine Literal.castType p₀ ?_
    rcases hn with rfl|rfl <;> decide +kernel)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact j₀)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Literal.throughTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact g₀)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact f₀)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Family.edgeTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact t₀)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact frontTyped Γ n b₀ h)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Literal.directTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Family.arrowsTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Family.boundaryTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact y₀)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact b₀)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Literal.sourceTyped Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Cancel.termTyped _ n)
  intro j t ρ h
  cases h.1
theorem assign0 : SubOK (context 0).env (stage Γ 0) (args 0) :=
  assignment Γ 0 (.inl rfl) (spaceTyped0 Γ) (hornsTyped0 Γ)
    (Pullback.Standard.space0 Γ) (Pullback.Standard.arrow0 Γ)
    (rhoTyped0 Γ) (Branch.acrossTyped0 Γ) (Pullback.Standard.map0 Γ)
    (retainedTyped0 Γ) (Branch.arrowTyped0 Γ) (Literal.compatible0 Γ)
    (Pullback.Standard.preserves0 Γ)
theorem assign1 : SubOK (context 1).env (stage Γ 1) (args 1) :=
  assignment Γ 1 (.inr rfl) (spaceTyped1 Γ) (hornsTyped1 Γ)
    (Pullback.Standard.space1 Γ) (Pullback.Standard.arrow1 Γ)
    (rhoTyped1 Γ) (Branch.acrossTyped1 Γ) (Pullback.Standard.map1 Γ)
    (retainedTyped1 Γ) (Branch.arrowTyped1 Γ) (Literal.compatible1 Γ)
    (Pullback.Standard.preserves1 Γ)
end Slots
end Square
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
