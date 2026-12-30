import FlatParameters.DecoratedReflection

/-! Recover the original local condition from pointed initiality. For a requested path q, use q to transport the source marking to the target and reconstruct q by path induction. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Vertical
open Script Sorting

def initial (i : Nat) (s a p t r x v : Script) :=
  piT (fiberT s p x) fun w => contr (edges i s a p t r x v w)

def converseType (i : Nat) := Selection.parameters i piT fun s a p t r =>
  piT a fun x => piT (fiberT s p x) fun v =>
    arr (initial i s a p t r x v) (Selection.localAt s p t r (fst v))

def converseBody (i : Nat) := lam (reflectionType i) fun reflect =>
  lam (relinkType i) fun reset =>
  Selection.parameters i lam fun s a p t r =>
    lam a fun x => lam (fiberT s p x) fun v =>
    lam (initial i s a p t r x v) fun init =>
      let f := fst v
      let b := Selection.boundary s p
      lam s fun g => lam (Selection.paths p f g) fun q =>
        let y := app p f
        let z := app p g
        let l := snd v
        let w := pair (fiberT s p x) g (move i a y z q x l)
        let h := bin (bin (bin reset a y) z q) x l
        let u := app (act reflect t b r (mark s p x) (label i s a p x v w)) (app init w)
        let m := lam (path y z) fun k => contr (Selection.fills s p t r f g k)
        transport i (path y z) m (common i a p x v w) u q h

def converseInputs (i : Nat) := arr (reflectionType i) (arr (relinkType i) (converseType i))
theorem converseBodyTyped : Every .empty (converseBody 0).read (converseInputs 0).read :=
  verified (t := converseBody 0) (a := converseInputs 0) 80 (by unfold derivable; decide +kernel)


def converseProof := bin (converseBody 0) reflectProof (relink 0)
theorem converseTyped : Every .empty converseProof.read (converseType 0).read :=
  (converseBodyTyped.app reflectTyped).app relinkTyped
end Vertical
end RSTT.FlatParameters.Derivation
