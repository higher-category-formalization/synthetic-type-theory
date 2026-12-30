import FlatParameters.AnchorMaps

namespace RSTT.FlatParameters.Derivation.AnchoredSections
open TT Script Sorting
set_option maxRecDepth 18000
set_option maxHeartbeats 4100000

/-! Evaluation at reflexivity determines the whole dependent
family of markings. First fix a path, then use function extensionality. -/

def rebuilt (n : Nat) (a u b x s i : Script) :=
  mark n a u b x (values a s) (label b s) i

def withSection (n : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script → Script) :=
  parameters n bind fun a u b x => bind (space n a u b x) fun s => bind a (body a u b x s)

def atPath (n : Nat) (a u b x s i q : Script) :=
  path (app (rebuilt n a u b x s i) q) (app (snd (app s i)) q)

def labelTerm (n : Nat) :=
  withSection n lam fun a u b x s i => lam (path b i) fun p =>
    let m := lam a fun j => lam (path b j) (atPath n a u b x s j)
    elim n a b m (refl (label b s)) i p

def labelType (n : Nat) :=
  withSection n piT fun a u b x s i => piT (path b i) (atPath n a u b x s i)

theorem labelChecked : Every .empty (labelTerm 0).read (labelType 0).read :=
  verified (t:=labelTerm 0) (a:=labelType 0) 90 (by unfold derivable; decide +kernel)

def compareLabels (n : Nat) :=
  lam (extType n) fun e => lam (labelType n) fun k =>
  withSection n lam fun a u b x s i =>
    let q := lam (path b i) fun p => path (fst (app s i)) (app (Limits.points n a u b x i) p)
    let h := bin (bin (bin k a u) b x) s i
    app (bin (bin e (path b i) q) (rebuilt n a u b x s i) (snd (app s i))) h

def compareType (n : Nat) :=
  withSection n piT fun a u b x s i => path (rebuilt n a u b x s i) (snd (app s i))
def compareInputs (n : Nat) := arr (extType n) (arr (labelType n) (compareType n))

theorem compareChecked : Every .empty (compareLabels 0).read (compareInputs 0).read :=
  verified (t:=compareLabels 0) (a:=compareInputs 0) 90 (by unfold derivable; decide +kernel)

def labels := bin (compareLabels 0) extProof (labelTerm 0)
theorem labelsReady : Every .empty labels.read (compareType 0).read :=
  (compareChecked.app funext).app labelChecked

end RSTT.FlatParameters.Derivation.AnchoredSections
