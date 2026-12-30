import FlatParameters.InitialObjects
import FlatParameters.InitialCriterion

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Inverses
open Script Sorting

def marked (i : Nat) (s a p t r x : Script) :=
  let d := fiberT s p x
  lam d fun v => lam d (Vertical.edges i s a p t r x v)

def localType (i : Nat) := Selection.parameters i piT fun s a p t r =>
  piT a fun x => arr (uniqueInitial (fiberT s p x) (marked i s a p t r x))
    (Selection.coherentPath s p (Selection.property s p t r) x)

def localBody (i : Nat) := lam (Vertical.localType i) fun k =>
  Selection.parameters i lam fun s a p t r => lam a fun x =>
    let d := fiberT s p x
    let m := marked i s a p t r x
    let b := Selection.chosen s p t r x
    lam (uniqueInitial d m) fun u => lam b fun v => lam b fun w =>
      let y := Selection.pointed s p x
      let l := fun z => app (bin (Vertical.act k s a p t r) x (y z)) (snd (snd z))
      bin (bin u (y v) (y w)) (l v) (l w)
def localInputs (i : Nat) := arr (Vertical.localType i) (localType i)

theorem localBodyTyped : Every .empty (localBody 0).read (localInputs 0).read :=
  verified (t := localBody 0) (a := localInputs 0) 80 (by unfold derivable; decide +kernel)


def localProof := app (localBody 0) Vertical.localProof
theorem localTyped : Every .empty localProof.read (localType 0).read :=
  localBodyTyped.app Vertical.localTyped

end Inverses
end RSTT.FlatParameters.Derivation
