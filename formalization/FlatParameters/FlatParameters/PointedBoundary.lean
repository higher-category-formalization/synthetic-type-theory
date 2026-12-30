import FlatParameters.EndpointPaths

/-! A boundary includes its path between initial values. Keep the chosen start in the total space of boundaries. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Vertical
open Script Sorting

abbrev Args := Script → Script → Script → Script → Script

def context (i : Nat) (b : Script → (Script → Script) → Script) (k : Args) :=
  b (U i) fun s => b (U i) fun a => b (arr s a) fun p => b a (k s a p)

def liftAt (p x b : Script) := path (app p (fst b)) x
def flagged (s p x : Script) := sig (Selection.boundary s p) (liftAt p x)
def flag (s p x b r : Script) := pair (flagged s p x) b r

def start (s p x b r : Script) := pair (fiberT s p x) (fst b) r
def finish (i : Nat) (s a p x b r : Script) :=
  let f := fst b
  let g := fst (snd b)
  let u := snd (snd b)
  pair (fiberT s p x) g (move i a (app p f) (app p g) u x r)

def common (i : Nat) (a p x v w : Script) :=
  link i a (app p (fst v)) (app p (fst w)) x (snd v) (snd w)
def span (i : Nat) (s a p x v w : Script) :=
  Selection.sides s p (fst v) (fst w) (common i a p x v w)
def label (i : Nat) (s a p x v w : Script) :=
  flag s p x (span i s a p x v w) (snd v)

def reconstruct (i : Nat) (s a p x b r : Script) :=
  label i s a p x (start s p x b r) (finish i s a p x b r)

def comparison (i : Nat) (s a p x b : Script) :=
  piT (liftAt p x b) fun r => path (reconstruct i s a p x b r) (flag s p x b r)
def reconstructType (i : Nat) := context i piT fun s a p x =>
  piT (Selection.boundary s p) (comparison i s a p x)

def restore (i : Nat) := lam (relinkType i) fun round =>
  context i lam fun s a p x =>
    let b := Selection.boundary s p
    let m := comparison i s a p x
    lam b fun z => split z (lam b m) (lam s fun f =>
      let d := Selection.tail s p f
      lam d fun y => split y (lam d fun t => m (pair b f t))
        (lam s fun g => lam (Selection.paths p f g) fun q => lam (path (app p f) x) fun r =>
          let k := lam (Selection.paths p f g) fun v =>
            flag s p x (Selection.sides s p f g v) r
          ap k (bin (bin (bin round a (app p f)) (app p g) q) x r)))

def restoreInputs (i : Nat) := arr (relinkType i) (reconstructType i)

theorem restoreTyped : Every .empty (restore 0).read (restoreInputs 0).read :=
  verified (t := restore 0) (a := restoreInputs 0) 80 (by unfold derivable; decide +kernel)


def restored := app (restore 0) (relink 0)
theorem restoredTyped : Every .empty restored.read (reconstructType 0).read :=
  restoreTyped.app relinkTyped

end Vertical
end RSTT.FlatParameters.Derivation
