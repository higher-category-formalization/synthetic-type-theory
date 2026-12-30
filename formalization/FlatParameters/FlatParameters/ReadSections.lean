import FlatParameters.MarkAction

/-! Keeping the marking while evaluating a diagram on an interval of sections. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def diagram (a k u : Script) := piT a fun i => arr (app k i) (app u i)
def sample (a t w : Script) := lam a fun i => bin t i (app w i)
def markedAt (t b l x : Script) := path (bin t b (app l b)) x
def access (b k l : Script) := centered (app k b) (app l b)
def atPath (n : Nat) (a u b t l x r w p : Script) :=
  let v := Vertical.move n (app u b) (bin t b (app l b)) (bin t b (app w b)) p x r
  tag a u b x (sample a t w) v

def read (n : Nat) (a u b t l x r q w : Script) :=
  atPath n a u b t l x r w (ap (app t b) (app q (app w b)))

def frame (n : Nat) (bind : Script → (Script → Script) → Script)
    (v : Script → Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (arr a (U n)) fun u => bind a fun b =>
  bind (arr a (U n)) fun k => bind (sections a k) fun l => bind (access b k l) fun q =>
  bind (diagram a k u) fun t => bind (app u b) fun x => bind (markedAt t b l x) (v a u b k l q t x)

def reading (n : Nat) (a u b k l q t x r : Script) :=
  lam (sections a k) (read n a u b t l x r q)

def readType (n : Nat) := frame n piT fun a u b k _ _ _ x _ =>
  arr (sections a k) (based a u b x)
def readOp (n : Nat) := frame n lam (reading n)

def hitType (n : Nat) := frame n piT fun a u b k l q t x r =>
  piT (sections a k) fun w => piT (sections a k) fun z =>
  piT (path w z) fun _ =>
    piT (path (bin t b (app l b)) (bin t b (app z b))) fun p =>
    arr (path (ap (app t b) (app q (app z b))) p)
      (path (read n a u b t l x r q w) (atPath n a u b t l x r z p))

def hit (n : Nat) := frame n lam fun a u b k l q t x r =>
  lam (sections a k) fun w => lam (sections a k) fun z =>
  lam (path w z) fun e =>
    let h := path (bin t b (app l b)) (bin t b (app z b))
    lam h fun p => lam (path (ap (app t b) (app q (app z b))) p) fun eq =>
      let v := read n a u b t l x r q
      let g := ap (reading n a u b k l q t x r) e
      let j := ap (lam h (atPath n a u b t l x r z)) eq
      joinPath n (based a u b x) (v w) (v z) (atPath n a u b t l x r z p) g j

theorem readOpTyped : Every .empty (readOp 0).read (readType 0).read :=
  verified (t := readOp 0) (a := readType 0) 80 (by unfold derivable; decide +kernel)

theorem hitTyped : Every .empty (hit 0).read (hitType 0).read :=
  verified (t := hit 0) (a := hitType 0) 80 (by unfold derivable; decide +kernel)



end Segment
end RSTT.FlatParameters.Derivation
