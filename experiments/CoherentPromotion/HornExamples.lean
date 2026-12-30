import FlatParameters.RhoTotalHorn

/-! A horn in a total space, with two freely varying arrows
and an arbitrary path between their sources. -/
open RSTT RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open Script Promotion.Rho Promotion.Rho.Outer
set_option maxRecDepth 31000
set_option maxHeartbeats 7600000

namespace HornExamples

def outgoing (i b z : Script) :=
  sig (arr i z) fun u => sig (arr i z) fun v =>
    app (app (lam (arr i z) fun f => lam (arr i z) fun g =>
      path (app f b) (app g b)) u) v
def sections (i b x a h : Script) :=
  let f := fst h
  let g := fst (snd h)
  let p := snd (snd h)
  sig (piT i fun t => app a (app f t)) fun s =>
    sig (piT i fun t => app a (app g t)) fun w =>
      path (transport 0 x a (app f b) (app s b) (app g b) p) (app w b)
def desired (n : Nat) := piT (U 0) fun i => piT i fun b =>
  piT (U n) fun x => piT (arr x (U 0)) fun a =>
    eqv (outgoing i b (sig x (app a))) (sig (outgoing i b x) (sections i b x a))
      (Outer.comparison n i b x a)
example (Γ : Env) : Judges Γ (comparisonProof 0) (desired 0).read := comparisonTyped0 Γ
example (Γ : Env) : Judges Γ (comparisonProof 1) (desired 1).read := comparisonTyped1 Γ

def i := free 0
def b := free 1
def x := free 2
def a := free 3
def w := free 4
def image := app (Outer.comparison 1 i b x a) w
def code := app (encode 1 x a (app (fst w) b) (app (fst (snd w)) b)) (snd (snd w))
def read (u : Script) := (u 5).raw

example : Conv (read (fst (fst image))) (read (lam i fun t => fst (app (fst w) t))) :=
  ((conversion _ _ 90).get (by decide +kernel)).down
example : Conv (read (fst (snd (snd image)))) (read (lam i fun t => snd (app (fst (snd w)) t))) :=
  ((conversion _ _ 90).get (by decide +kernel)).down
example : Conv (read (snd (snd (fst image)))) (read (fst code)) :=
  ((conversion _ _ 90).get (by decide +kernel)).down
example : Conv (read (snd (snd (snd image)))) (read (snd code)) :=
  ((conversion _ _ 90).get (by decide +kernel)).down

end HornExamples
