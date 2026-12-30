import FlatParameters.SegmentPath
import FlatParameters.EndpointPaths

/-! An equality of pointed sections from a homotopy and one specified path over its value at the basepoint. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def sections (a u : Script) := piT a (app u)
def point (a u b : Script) := lam (sections a u) fun f => app f b
def based (a u b x : Script) := fiberT (sections a u) (point a u b) x
def tag (a u b x f r : Script) := pair (based a u b x) f r

def matchAt (n : Nat) (a u b x f g h : Script) :=
  piT (path (app f b) x) fun r => piT (path (app g b) x) fun q =>
    arr (path (Vertical.move n (app u b) (app f b) (app g b) (app h b) x r) q)
      (path (tag a u b x f r) (tag a u b x g q))

def over (n : Nat) (bind : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (arr a (U n)) fun u => bind a fun b =>
    bind (app u b) fun x => bind (sections a u) fun f => bind (sections a u) (k a u b x f)

def alongType (n : Nat) := over n piT fun a u b x f g =>
  piT (path f g) fun p => matchAt n a u b x f g (app (happly n a u f g) p)
def along (n : Nat) := over n lam fun a u b x f g =>
  lam (path f g) fun p =>
    let w := lam (sections a u) fun l => lam (path f l) fun z =>
      matchAt n a u b x f l (app (happly n a u f l) z)
    let r := path (app f b) x
    let base := lam r fun j => lam r fun k => lam (path j k) fun h =>
      ap (lam r (tag a u b x f)) h
    elim n (sections a u) f w base g p

def homotopyType (n : Nat) := over n piT fun a u b x f g =>
  piT (hom a f g) (matchAt n a u b x f g)
def homotopyBody (n : Nat) := lam (strongType n) fun ext => lam (alongType n) fun pull =>
  over n lam fun a u b x f g => lam (hom a f g) fun h =>
    let p := fst (app (bin (bin ext a u) f g) h)
    let t := app (bin (bin (bin pull a u) b x) f g) (fst p)
    transport n (hom a f g) (lam (hom a f g) (matchAt n a u b x f g))
      (app (happly n a u f g) (fst p)) t h (snd p)
def homotopyInputs (n : Nat) := arr (strongType n) (arr (alongType n) (homotopyType n))

theorem alongTyped : Every .empty (along 0).read (alongType 0).read :=
  verified (t := along 0) (a := alongType 0) 80 (by unfold derivable; decide +kernel)

theorem homotopyBodyTyped : Every .empty (homotopyBody 0).read (homotopyInputs 0).read :=
  verified (t := homotopyBody 0) (a := homotopyInputs 0) 80 (by unfold derivable; decide +kernel)


def basedExt := bin (homotopyBody 0) strongProof (along 0)
theorem basedExtTyped : Every .empty basedExt.read (homotopyType 0).read :=
  (homotopyBodyTyped.app strongTyped).app alongTyped

end Segment
end RSTT.FlatParameters.Derivation
