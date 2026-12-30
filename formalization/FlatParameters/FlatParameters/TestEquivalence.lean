import FlatParameters.TriangleTest
import FlatParameters.HornUniqueness
import FlatParameters.MixedExt
import FlatParameters.BiImplication

/-! Upgrade both directions for a proposition-valued test. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace Sorting
open Script

def sectionProp (_n : Nat) (ext z p h c : Script) :=
  let b := piT z fun u => app p (app h u)
  lam b fun x => lam b fun y =>
    let k := bin ext z (lam z fun u => app p (app h u))
    app (bin k x y) (lam z fun u => bin (app c (app h u)) (app x u) (app y u))

def squareTests (i t l r x h p : Script) :=
  piT (arr i (arr i x)) fun u => app p (onSquare t h l r u)
def triangleTests (t x h p : Script) :=
  piT (arr t x) fun f => app p (onTriangle t h f)
def above (n : Nat) (t p : Script) := piT (arr t (U n)) fun d => isProp (app p d)
def compareType (n : Nat) := piT (U n) fun i => piT (U n) fun t =>
  piT (arr t i) fun l => piT (arr t i) fun r => arr (test n i t l r)
    (piT (arr (arr t (U n)) (U n)) fun p => arr (above n t p)
      (piT (U (n+1)) fun x => piT (arr x (U n)) fun h =>
      equiv (squareTests i t l r x h p) (triangleTests t x h p)))

def propSectionsType (n : Nat) := piT (U (n+1)) fun z => piT (U (n+1)) fun y =>
  piT (arr y (U n)) fun p => piT (arr z y) fun h =>
  arr (piT y fun v => isProp (app p v)) (isProp (piT z fun u => app p (app h u)))

def propSectionsBody (n : Nat) := lam (extTypeAt (n+1) n) fun ext =>
  lam (U (n+1)) fun z => lam (U (n+1)) fun y => lam (arr y (U n)) fun p =>
  lam (arr z y) fun h => lam (piT y fun v => isProp (app p v)) fun c =>
    sectionProp n ext z p h c

def propSectionsInputs (n : Nat) := arr (extTypeAt (n+1) n) (propSectionsType n)
theorem propSectionsTyped :
    Every .empty (propSectionsBody 0).read (propSectionsInputs 0).read :=
  verified (t := propSectionsBody 0) (a := propSectionsInputs 0) 80 (by unfold derivable; decide +kernel)

def propSections := Expr.two .app (shift 0 (propSectionsBody 0).read) (Mixed.ext 0)
theorem propSectionsAt (Γ : Env) : Judges Γ propSections (propSectionsType 0).read := by
  have t : Judges Γ (shift 0 (propSectionsBody 0).read) ((extTypeAt 1 0).read.fn
      (propSectionsType 0).read) := propSectionsTyped.closed 0 Γ
  exact t.applyFn (Mixed.extTyped Γ 0)

def compareBody (n : Nat) := lam (bothType (n+1)) fun convert =>
  lam (propSectionsType n) fun ext =>
  lam (U n) fun i => lam (U n) fun t => lam (arr t i) fun l => lam (arr t i) fun r =>
  lam (test n i t l r) fun theoremOne =>
  lam (arr (arr t (U n)) (U n)) fun p => lam (above n t p) fun c =>
  lam (U (n+1)) fun x => lam (arr x (U n)) fun h =>
    let a := squareTests i t l r x h p
    let b := triangleTests t x h p
    let f := app (bin theoremOne x h) p
    let z := arr i (arr i x)
    let g := lam b fun y => lam z fun u =>
      app y (lam t fun v => bin u (app l v) (app r v))
    let left := app (bin (bin ext z (arr t (U n))) p (lam z (onSquare t h l r))) c
    let right := app (bin (bin ext (arr t x) (arr t (U n))) p (lam (arr t x) (onTriangle t h))) c
    let law := bin (bin convert a b) f g
    bin law left right

def compareInputs (n : Nat) := arr (bothType (n+1)) (arr (propSectionsType n) (compareType n))
theorem compareBodyTyped :
    Every .empty (compareBody 0).read (compareInputs 0).read :=
  verified (t := compareBody 0) (a := compareInputs 0) 80 (by unfold derivable; decide +kernel)

def prepared := evaluate (shift 0 (compareBody 0).read) (both 1) propSections
theorem preparedTyped (Γ : Env) : Judges Γ prepared (compareType 0).read := by
  have t : Judges Γ (shift 0 (compareBody 0).read) ((bothType 1).read.fn
      ((propSectionsType 0).read.fn (compareType 0).read)) := compareBodyTyped.closed 0 Γ
  exact (t.applyFn (bothTyped Γ 1)).applyFn (propSectionsAt Γ)

end Sorting
end RSTT.FlatParameters.Derivation
