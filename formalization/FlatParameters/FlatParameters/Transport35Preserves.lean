import FlatParameters.Transport35Choice
import FlatParameters.EdgeComposition

/-! LICS 2026, Lemma 35. Interval transport preserves local
cocartesian edges, via the composition theorem on the product. -/

namespace RSTT.FlatParameters.Derivation.Transport35
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

open Product
set_option pp.maxSteps 450

def assumptions (n : Nat) (k : TT.Binder) (q : Expr) :=
  Expr.bind k (.univ n) (.bind k family (.bind k rez (.bind k inner (.bind k lines q))))
theorem close {n : Nat} {Γ : Env} {p q : Expr} (z : Judges (stage Γ n) p q) :
    Judges Γ (assumptions n .lam p) (assumptions n .pi q) :=
  .lam (.typeU n) (.lam (parameter Γ n) (.lam (rezSort Γ n)
    (.lam (innerSort Γ n) (.lam (lineSort Γ n) z))))

def criterion (n : Nat) :=
  app (four (fun _ => EdgeComposition.composition n) B A R V) W 5
def sweep (n : Nat) := Expr.two .app (evaluate (Combination.specialize n) (X 5) (A 5)) (criterion n)
def withLifts := all present (preserves X A)

variable (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1)
include hn
theorem criterionTyped : Judges (stage Γ n) (criterion n) (condition 5) := by
  have e : Judges (stage Γ n) (EdgeComposition.composition n) (EdgeComposition.rule n) := by
    rcases hn with rfl|rfl
    · exact EdgeComposition.compositionTyped0 _
    · exact EdgeComposition.compositionTyped1 _
  have b := (e.app (variableB Γ n)).app (variableA Γ n)
  have a := (b.app (variableR Γ n)).app (variableV Γ n)
  exact a.app (variableW Γ n)

theorem sweepTyped : Judges (stage Γ n) (sweep n) (withLifts 5) := by
  have h : Every .empty (Combination.op n) (Combination.result n 0) := by
    rcases hn with rfl|rfl
    · exact Combination.ready0
    · exact Combination.ready1
  have s := Combination.typed n hn h (stage Γ n)
  have t := (s.app (variableX Γ n)).app (variableA Γ n)
  exact t.app (criterionTyped Γ n hn)

def picked (n : Nat) := Expr.two .app (sweep n) (verticals 5)
def image (h : Form) (k : Nat) :=
  GlueLift.Preserves (X k) (level X A lo k) (level X A hi k) (transport X A h k)
def allChoices (n : Nat) := Expr.bind .lam Product.chosen
  (.two .app ((sweep n).wk 0) (H 6))
def arbitrary (n : Nat) := assumptions n .lam (allChoices n)
def arbitraryType (n : Nat) := assumptions n .pi (.bind .pi Product.chosen (image H 6))
def proof (n : Nat) := assumptions n .lam (picked n)
def statement (n : Nat) := assumptions n .pi (image verticals 5)

theorem onChosen : Judges (stage Γ n) (picked n) (image verticals 5) := by
  exact (sweepTyped Γ n hn).app (selectTyped Γ n hn)

theorem onAll : Judges (stage Γ n) (allChoices n) (.bind .pi Product.chosen (image H 6)) := by
  have u : Judges (context Γ n) (H 6) (present 6) :=
    (Judges.here (a:=Product.chosen)).conv ((supplySort Γ n hn).wk _) (convWk markBeta)
  exact .lam (liftSort Γ n hn) (((sweepTyped Γ n hn).wk _).app u)

omit hn in
theorem arbitraryTyped0 : Judges Γ (arbitrary 0) (arbitraryType 0) :=
  close (onAll Γ 0 (.inl rfl))
omit hn in
theorem arbitraryTyped1 : Judges Γ (arbitrary 1) (arbitraryType 1) :=
  close (onAll Γ 1 (.inr rfl))
omit hn in
theorem transportTyped0 : Judges Γ (proof 0) (statement 0) :=
  close (onChosen Γ 0 (.inl rfl))
omit hn in
theorem transportTyped1 : Judges Γ (proof 1) (statement 1) :=
  close (onChosen Γ 1 (.inr rfl))

end RSTT.FlatParameters.Derivation.Transport35
