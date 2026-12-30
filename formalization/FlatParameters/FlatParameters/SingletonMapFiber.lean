import FlatParameters.VerticalStationary
import FlatParameters.GlobalExt

/-! Every function of constant fibers sends a local section to a local section if both marked sections are stationary and the target has chosen lifts. -/
namespace RSTT.FlatParameters.Derivation.SingletonMap
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Fiber
open GlueLift (mapType)
open VerticalTransport (constantAt)
def result (i m a d h : Form) :=
  GlueLift.preserves i (const i a) (const i h) (app m (const i a)) (app m (const i d))
def data (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k (mapType i) fun m => k (U 0) fun a =>
  k (U 0) fun d => k (arr a d) fun h => k (constantAt i m a) fun sa =>
  k (constantAt i m d) fun sd =>
  k (GlueLift.select i b (const i d) (app m (const i d))) (body i b m a d h sa sd)
def rule := data all fun i _ m a d h _ _ _ => result i m a d h
def proof := lam GluingHorn.fe fun ext => data lam fun i b m a d h sa sd w =>
  lam (arr i a) fun t => lam (two m (const i a) t) fun p =>
    let start := app h (app t b)
    let v := app w start
    let z := fst v
    let img := lam i fun j => app h (app t j)
    let localZ := snd (snd v)
    let path := lam i fun j =>
      let p₁ := four sd z localZ j b
      let p₂ := fst (snd v)
      let p₃ := ap h (four sa t p b j)
      let r := chain 0 d (app z j) (app z b) start p₁ p₂
      chain 0 d (app z j) start (app img j) r p₃
    let line := five ext i (const i d) z img path
    carry 0 (arr i d) (app m (const i d)) z localZ img line
def expected := arr GluingHorn.fe rule
theorem proofChecked : Every .empty (proof 0) (expected 0) :=
  validate (by unfold accepts; decide +kernel)
def op := Expr.two .app (proof 0) extProof.read
theorem ready : Every .empty op (rule 0) := proofChecked.app GluingHorn.feTyped
end Fiber

end RSTT.FlatParameters.Derivation.SingletonMap
