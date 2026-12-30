import FlatParameters.PromotionContract
import FlatParameters.DecoratedContraction
import FlatParameters.DecoratedReflection

/-! Fix the first edge by a path in both source and target. The incoming corner path and the path fixing the edge are independent. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

namespace Promotion.FixedSide
open Script Sorting Restricted

def decorate (b y : Script) := lam b fun z => path (fst z) y
def fixed (b t r y : Script) :=
  let d := decorate b y
  eqv (Vertical.along t b r d) (Vertical.full b d) (Vertical.project t b r d)
def test (s g k l t r q : Script) := piT s fun y => arr (app q y) (fixed (rim s g k l) t r y)
def data (n : Nat) (bind : Script → (Script → Script) → Script)
    (u : Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (U n) fun s => bind (U n) fun g =>
  bind (arr s a) fun p => bind (arr g a) fun l => bind (U n) fun t =>
  bind (arr t (rim s g p l)) fun r => bind (arr s (U n)) (u a s g p l t r)

def introType (n : Nat) := data n piT fun _ s g k l t r q =>
  arr (overLocal s g k l t r q) (test s g k l t r q)
def elimType (n : Nat) := data n piT fun _ s g k l t r q =>
  arr (test s g k l t r q) (overLocal s g k l t r q)

def introArgs (n : Nat) := arr (Vertical.liftType n) (arr (etaType n) (introType n))
def introBody (n : Nat) := lam (Vertical.liftType n) fun extend => lam (etaType n) fun repack =>
  data n lam fun a s g k l t r q =>
    let b := rim s g k l
    lam (overLocal s g k l t r q) fun u => lam s fun y => lam (app q y) fun v =>
      let d := decorate b y
      lam (Vertical.full b d) fun w =>
        let z := fst w
        let f := fst z
        let back := elim n s f (lam s fun x => lam (path f x) fun _ => arr (app q x) (app q f))
          (idF (app q f)) y (snd w)
        let c := bin (bin u f (app back v)) (fst (snd z)) (snd (snd z))
        let e := bin (bin (bin repack a s) g k) l z
        let h := transport n b (lam b fun x => contr (fiberT t r x)) (rebuild s g k l z) c z e
        app (Vertical.act extend t b r d w) h

def elimArgs (n : Nat) := arr (Vertical.reflectionType n) (elimType n)
def elimBody (n : Nat) := lam (Vertical.reflectionType n) fun forget =>
  data n lam fun _ s g k l t r q =>
    let b := rim s g k l
    lam (test s g k l t r q) fun u => lam s fun y => lam (app q y) fun v =>
      lam g fun z => lam (path (app k y) (app l z)) fun p =>
        let d := decorate b y
        let w := pair (Vertical.full b d) (corner s g k l y z p) (refl y)
        app (Vertical.act forget t b r d w) (app (bin u y v) w)

theorem introBodyTyped : Every .empty (introBody 0).read (introArgs 0).read :=
  verified (t := introBody 0) (a := introArgs 0) 80 (by unfold derivable; decide +kernel)

theorem elimBodyTyped : Every .empty (elimBody 0).read (elimArgs 0).read :=
  verified (t := elimBody 0) (a := elimArgs 0) 80 (by unfold derivable; decide +kernel)


def toFixed := bin (introBody 0) Vertical.liftProof (restore 0)
def fromFixed := app (elimBody 0) Vertical.reflectProof
theorem toFixedTyped : Every .empty toFixed.read (introType 0).read :=
  (introBodyTyped.app Vertical.liftTyped).app restoreChecked
theorem fromFixedTyped : Every .empty fromFixed.read (elimType 0).read :=
  elimBodyTyped.app Vertical.reflectTyped

end Promotion.FixedSide
end RSTT.FlatParameters.Derivation
