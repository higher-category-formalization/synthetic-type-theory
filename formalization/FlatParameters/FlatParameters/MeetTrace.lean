import FlatParameters.TracePackage

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

abbrev Laws := Script → Script → Script → Script → Script → Script → Script → Script →
  Script → Script → Script → Script → Script
def lattice (n : Nat) (bind : Script → (Script → Script) → Script) (z : Laws) :=
  bind (U n) fun a => bind (op a) fun m => bind a fun b => bind a fun e =>
  bind (lower a m b) fun l => bind (upper a m e) fun h => bind (idem a m) fun d =>
  bind (unique a m) fun k => bind (comm a m) fun c => bind (assoc a m) fun s =>
  bind (arr a (U n)) fun u => bind (app u b) (z a m b e l h d k c s u)

def completeType (n : Nat) := lattice n piT fun a m b e l _ d k _ _ u x =>
  marked n a b e (sections a u) (app u b) (point a u b)
    (simplex a m u) (restriction a m u b l d k) x
def completeBody (n : Nat) := lam (output n) fun build => lam (bottomType n) fun bt =>
  lam (startType n) fun lo => lam (finishType n) fun hi =>
  lattice n lam fun a m b e l h d k c s u x =>
    let q := bin (bin (bin bt a m) b k) c l
    let small := fun op => app (bin (bin op a m) s d) k
    let startEq := bin (small lo) b l
    let finishEq := app (bin (small hi) e h) c
    let term := run build a m u b l d k q x (cut n a m s d)
    bin (app term e) startEq finishEq
def completeInputs (n : Nat) := arr (output n) (arr (bottomType n)
  (arr (startType n) (arr (finishType n) (completeType n))))

theorem completeBodyTyped : Every .empty (completeBody 0).read (completeInputs 0).read :=
  verified (t := completeBody 0) (a := completeInputs 0) 80 (by unfold derivable; decide +kernel)


def complete := bin (bin (completeBody 0) packaged bottom) atStart atFinish
theorem completeTyped : Every .empty complete.read (completeType 0).read :=
  (((completeBodyTyped.app packagedTyped).app bottomTyped).app atStartTyped).app atFinishTyped
end Segment
end RSTT.FlatParameters.Derivation
