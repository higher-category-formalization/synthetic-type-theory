import FlatParameters.RhoNested

/-! Eliminate both displayed arrows, then the dependency on their common-vertex path. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

namespace Outer

def bothAt (v i x a : Script) (q aim : Script → Script) (step : Script → Script → Script) :=
  let y := arr i x
  let p := line i a
  let d := sig y p
  act v y (lam y p) (lam d q) (lam (sig d q) aim) (lam y fun f => lam (p f) (step f))
def constructors (i b x a : Script)
    (c : Script → Script → Script → Script → Script → Script → Script) :=
  let e := arr i x
  piT e fun f => piT (line i a f) fun s => piT e fun g => piT (line i a g) fun t =>
  piT (path (app f b) (app g b)) fun p =>
  piT (codeAtPoint x a (app f b) (app g b) p (app s b) (app t b)) (c f s g t p)

def onArranged (l i b x a c f s : Script) :=
  let u := pair (Actual.displayed i x a) f s
  let v := Actual.displayed i x a
  let d := fun w => levels i b x a u w
  let aim := fun z => app c (pair (arranged i b x a) u z)
  fun h => bothAt l i x a d aim (fun g t =>
    let w := pair v g t
    let eqn := path (app f b) (app g b)
    let fam := fun p => codeAtPoint x a (app f b) (app g b) p (app s b) (app t b)
    byPair eqn fam (fun z => aim (pair (latter i b x a u) w z))
      (fun p e => bin (bin (bin h f s) g t) p e))

def arrangedStep (n : Nat) := lam (nestedRule n) fun l =>
  withPoint n lam fun i b x a =>
  let d := arranged i b x a
  lam (arr d (U n)) fun c =>
    lam (constructors i b x a fun f s g t p e => app c (ungroup i b x a f s g t p e)) fun h =>
      bothAt l i x a (latter i b x a) (app c)
        (fun f s => onArranged l i b x a c f s h)

def arrangedType (n : Nat) := withPoint n piT fun i b x a =>
  let d := arranged i b x a
  piT (arr d (U n)) fun c =>
    arr (constructors i b x a fun f s g t p e => app c (ungroup i b x a f s g t p e))
      (piT d (app c))

def arrangedArgs (n : Nat) := arr (nestedRule n) (arrangedType n)
theorem arrangedChecked0 : Every .empty (arrangedStep 0).read (arrangedArgs 0).read :=
  verified (t := arrangedStep 0) (a := arrangedArgs 0) 90 (by unfold derivable; decide +kernel)
theorem arrangedChecked1 : Every .empty (arrangedStep 1).read (arrangedArgs 1).read :=
  verified (t := arrangedStep 1) (a := arrangedArgs 1) 90 (by unfold derivable; decide +kernel)
def arrangedProof (n : Nat) := app (arrangedStep n) (nest n)
theorem arrangedReady0 : Every .empty (arrangedProof 0).read (arrangedType 0).read :=
  arrangedChecked0.app nestChecked0
theorem arrangedReady1 : Every .empty (arrangedProof 1).read (arrangedType 1).read :=
  arrangedChecked1.app nestChecked1
end Outer
end RSTT.FlatParameters.Derivation.Promotion.Rho
