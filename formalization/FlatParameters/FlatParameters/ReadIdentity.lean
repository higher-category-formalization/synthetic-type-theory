import FlatParameters.ReadSections

/-! Evaluating a constant diagram returns the pointed section. Use pointed extensionality for the eta expansion. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def constant (a k f : Script) := lam a fun i => lam (app k i) fun _ => app f i
def constantArgs (n : Nat) (bind : Script → (Script → Script) → Script)
    (v : Script → Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (arr a (U n)) fun u => bind a fun b =>
  bind (arr a (U n)) fun k => bind (sections a k) fun l => bind (access b k l) fun q =>
  bind (sections a u) fun f => bind (app u b) fun x => bind (path (app f b) x) (v a u b k l q f x)

def constantType (n : Nat) := constantArgs n piT fun a u b k l q f x r =>
  piT (sections a k) fun w =>
    path (read n a u b (constant a k f) l x r q w) (tag a u b x f r)
def constantBody (n : Nat) := lam (constType n) fun c => lam (homotopyType n) fun ext =>
  constantArgs n lam fun a u b k l q f x r => lam (sections a k) fun w =>
    let y := app f b
    let e := bin (bin (bin c (app k b) (app u b)) y (app l b)) (app w b) (app q (app w b))
    let t := constant a k f
    let j := ap (lam (path y y) (atPath n a u b t l x r w)) e
    let z := sample a t w
    let h := bin (bin (bin ext a u) b x) z f
    let m := bin (bin h (lam a fun i => refl (app f i)) r) r (refl r)
    joinPath n (based a u b x) (read n a u b t l x r q w)
      (tag a u b x z r) (tag a u b x f r) j m
def constantInputs (n : Nat) := arr (constType n) (arr (homotopyType n) (constantType n))

theorem constantBodyTyped : Every .empty (constantBody 0).read (constantInputs 0).read :=
  verified (t := constantBody 0) (a := constantInputs 0) 80 (by unfold derivable; decide +kernel)


def constantProof := bin (constantBody 0) (constAction 0) basedExt
theorem constantTyped : Every .empty constantProof.read (constantType 0).read :=
  (constantBodyTyped.app constActionTyped).app basedExtTyped

end Segment
end RSTT.FlatParameters.Derivation
