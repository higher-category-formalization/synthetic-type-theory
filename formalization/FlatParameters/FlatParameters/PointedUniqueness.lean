import FlatParameters.Reattach
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace Selection
open Script Sorting

def coherentPath (s p q x : Script) :=
  let b := tagged s p q x
  piT b fun u => piT b fun v => path (pointed s p x u) (pointed s p x v)

def eraseType (n : Nat) := tags n piT fun s _ p q x =>
  arr (isProp (tagged s p q x)) (coherentPath s p q x)
def erase (n : Nat) := tags n lam fun s _ p q x =>
  let b := tagged s p q x
  lam (isProp b) fun u => lam b fun v => lam b fun w =>
    ap (lam b (pointed s p x)) (bin u v w)

def returnType (n : Nat) := tags n piT fun s _ p q x =>
  arr (piT s fun f => isProp (app q f))
    (arr (coherentPath s p q x) (isProp (tagged s p q x)))
def returnInputs (n : Nat) := arr (restoreType n) (arr (stepType n) (returnType n))
def returnBody (n : Nat) := lam (restoreType n) fun repack => lam (stepType n) fun move =>
  tags n lam fun s a p q x =>
  let b := tagged s p q x
  let k := app (bin (bin repack s a) p q) x
  lam (piT s fun f => isProp (app q f)) fun hp =>
  lam (coherentPath s p q x) fun c =>
    let l := bin (bin (bin move s a) p q) x hp
    lam b fun u => lam b fun v =>
      let first := reversePath n b (again s p q x u) u (app k u)
      let pathOver := app (bin l (pointed s p x u) (pointed s p x v)) (bin c u v)
      let middle := bin pathOver (snd (snd u)) (snd (snd v))
      let last := app k v
      joinPath n b u (again s p q x u) v first
        (joinPath n b (again s p q x u) (again s p q x v) v middle last)

theorem eraseTyped :
    Every .empty (erase 0).read (eraseType 0).read :=
  verified (t := erase 0) (a := eraseType 0) 80 (by unfold derivable; decide +kernel)
theorem returnBodyTyped :
    Every .empty (returnBody 0).read (returnInputs 0).read :=
  verified (t := returnBody 0) (a := returnInputs 0) 80 (by unfold derivable; decide +kernel)

def returnProof := bin (returnBody 0) (restore 0) (step 0)
theorem returnTyped : Every .empty returnProof.read (returnType 0).read :=
  (returnBodyTyped.app restoreTyped).app stepTyped

end Selection
end RSTT.FlatParameters.Derivation
