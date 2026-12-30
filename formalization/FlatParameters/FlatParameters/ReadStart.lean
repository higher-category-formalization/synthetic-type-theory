import FlatParameters.ReadSections

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def sourceType (n : Nat) := frame n piT fun a u b k l q t x r =>
  piT (sections a k) fun w => arr (path w l)
    (path (read n a u b t l x r q w) (tag a u b x (sample a t l) r))
def sourceBody (n : Nat) := lam (hitType n) fun h => lam (selfType n) fun s =>
  frame n lam fun a u b k l q t x r =>
  lam (sections a k) fun w => lam (path w l) fun e =>
    let k0 := app k b
    let i := app l b
    let j := ap (lam (path i i) (ap (app t b))) (app (bin s k0 i) q)
    let apply := app (bin (bin (bin (bin h a u) b k) l q) t x) r
    bin (app (bin apply w l) e) (refl (bin t b i)) j
def sourceInputs (n : Nat) := arr (hitType n) (arr (selfType n) (sourceType n))

theorem sourceBodyTyped : Every .empty (sourceBody 0).read (sourceInputs 0).read :=
  verified (t := sourceBody 0) (a := sourceInputs 0) 80 (by unfold derivable; decide +kernel)


def source := bin (sourceBody 0) (hit 0) self
theorem sourceTyped : Every .empty source.read (sourceType 0).read :=
  (sourceBodyTyped.app hitTyped).app selfTyped

end Segment
end RSTT.FlatParameters.Derivation
