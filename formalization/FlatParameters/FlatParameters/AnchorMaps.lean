import FlatParameters.BasedValues
import FlatParameters.PointedHomotopy

namespace RSTT.FlatParameters.Derivation.AnchoredSections
open TT Script Sorting
set_option maxRecDepth 18000
set_option maxHeartbeats 4100000

/-! A section of the anchored family gives a based section.
Conversely path induction at b reconstructs all its markings. -/

def parameters (n : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (arr a (U n)) fun u => bind a fun b =>
  bind (app u b) (body a u b)

def space (n : Nat) (a u b x : Script) := piT a (Limits.anchored n a u b x)
def values (a s : Script) := lam a fun i => fst (app s i)
def label (b s : Script) := app (snd (app s b)) (refl b)

def collect (n : Nat) (a u b x : Script) := lam (space n a u b x) fun s =>
  Segment.tag a u b x (values a s) (label b s)

def reached (n : Nat) (a u b x f h i q : Script) :=
  let m := lam a fun j => lam (path b j) fun p =>
    path (app f j) (app (Limits.points n a u b x j) p)
  elim n a b m h i q

def mark (n : Nat) (a u b x f h i : Script) :=
  lam (path b i) (reached n a u b x f h i)
def rebuild (n : Nat) (a u b x : Script) := lam (Segment.based a u b x) fun z =>
  lam a fun i => pair (Limits.anchored n a u b x i) (app (fst z) i)
    (mark n a u b x (fst z) (snd z) i)

def collectTerm (n : Nat) := parameters n lam (collect n)
def collectType (n : Nat) := parameters n piT fun a u b x =>
  arr (space n a u b x) (Segment.based a u b x)
def rebuildTerm (n : Nat) := parameters n lam (rebuild n)
def rebuildType (n : Nat) := parameters n piT fun a u b x =>
  arr (Segment.based a u b x) (space n a u b x)

theorem collectChecked : Every .empty (collectTerm 0).read (collectType 0).read :=
  verified (t:=collectTerm 0) (a:=collectType 0) 80 (by unfold derivable; decide +kernel)

theorem rebuildChecked : Every .empty (rebuildTerm 0).read (rebuildType 0).read :=
  verified (t:=rebuildTerm 0) (a:=rebuildType 0) 80 (by unfold derivable; decide +kernel)

end RSTT.FlatParameters.Derivation.AnchoredSections
