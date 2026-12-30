import FlatParameters.FactorBoundary

/-! Restriction of triangles to boundaries, marked on the first side by the local predicate. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Factor
open Script Sorting Selection

open Promotion.Restricted
def sub (s p t r : Script) := label s p (property s p t r)
def source (s p t r : Script) := Vertical.along t (boundary s p) r (sub s p t r)
def side (s p t r : Script) := Vertical.project t (boundary s p) r (sub s p t r)
def decoratedType (n : Nat) := parameters n piT fun s _ p t r =>
  eqv (source s p t r) (marked s p (property s p t r)) (side s p t r)
def decoratedBody (n : Nat) := lam (Vertical.liftType n) fun extend => lam (etaType n) fun repack =>
  parameters n lam fun s a p t r =>
    let b := boundary s p
    let d := sub s p t r
    lam (Vertical.full b d) fun w =>
      let z := fst w
      let u := bin (snd w) (fst (snd z)) (snd (snd z))
      let e := bin (bin (bin repack a s) s p) p z
      let h := transport n b (lam b fun x => contr (fiberT t r x)) (rebuild s s p p z) u z e
      app (Vertical.act extend t b r d w) h
def decoratedArgs (n : Nat) := arr (Vertical.liftType n) (arr (etaType n) (decoratedType n))
theorem decoratedBodyTyped : Every .empty (decoratedBody 0).read (decoratedArgs 0).read :=
  verified (t := decoratedBody 0) (a := decoratedArgs 0) 80 (by unfold derivable; decide +kernel)



def decorated := bin (decoratedBody 0) Vertical.liftProof (Promotion.Restricted.restore 0)
theorem decoratedTyped : Every .empty decorated.read (decoratedType 0).read :=
  (decoratedBodyTyped.app Vertical.liftTyped).app restoreChecked
end Factor
end RSTT.FlatParameters.Derivation
