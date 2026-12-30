import FlatParameters.TrianglePath

/-! Sorting does not use linearity or proof irrelevance outside the
comparison witnesses. The equations are propositional. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace Sorting
open Script

def comm (a m : Script) := piT a fun x => piT a fun y =>
  path (bin m x y) (bin m y x)
def assoc (a m : Script) := piT a fun x => piT a fun y => piT a fun z =>
  path (bin m (bin m x y) z) (bin m x (bin m y z))
def absorb (a m j : Script) := piT a fun x => piT a fun y =>
  path (bin m x (bin j x y)) x

def applyPath (i : Nat) (a f x y p : Script) :=
  elim i a x (lam a fun v => lam (path x v) fun _ => path (app f x) (app f v))
    (refl (app f x)) y p

def ordered (i : Nat) (a m j c s b x y : Script) :=
  let v := bin j x y
  let p := ap (app m y) (bin c x y)
  let r := joinPath i a (bin m y v) (bin m y (bin j y x)) y p (bin b y x)
  joinPath i a (bin m (bin m x y) v) (bin m x (bin m y v)) (bin m x y)
    (app (bin s x y) v) (applyPath i a (app m x) (bin m y v) y r)

def sort (i : Nat) (a m j c s b : Script) := lam a fun x => lam a fun y =>
  mk a m (bin j x y) (bin m x y) (ordered i a m j c s b x y)

def signature (i : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  bind (U i) fun a => bind (op a) fun m => bind (op a) fun j =>
  bind (unique a m) fun u => bind (comm a m) fun d => bind (comm a j) fun c =>
  bind (assoc a m) fun s => bind (absorb a m j) fun b => bind (absorb a j m) fun l =>
    body a m j u d c s b l

def retract (a m f : Script) := piT (triangle a m) fun t =>
  path t (bin f (fst t) (fst (snd t)))

def retractType (i : Nat) := signature i piT fun a m j _ _ c s b _ =>
  retract a m (sort i a m j c s b)

def retractBody (i : Nat) := lam (pathType i) fun comparePath =>
  signature i lam fun a m j u d c s b l =>
    let f := sort i a m j c s b
    let motive := lam (triangle a m) fun t => path t (bin f (fst t) (fst (snd t)))
    lam (triangle a m) fun t => split t motive (lam a fun x => lam (fiber a m x) fun z =>
      split z (lam (fiber a m x) fun w => path (pair (triangle a m) x w) (bin f x (fst w)))
        (lam a fun y => lam (rel m x y) fun p =>
          let first := joinPath i a (bin m x y) (bin m y x) y (bin d x y) p
          let hi := joinPath i a x (bin j x (bin m x y)) (bin j x y)
            (reversePath i a (bin j x (bin m x y)) x (bin l x y)) (ap (app j x) (asT first (path (bin m x y) y)))
          let lo := reversePath i a (bin m x y) y first
          let k := app (bin comparePath a m) u
          let v := app (bin k x y) p
          app (bin (bin v (bin j x y) hi) (bin m x y) lo) (ordered i a m j c s b x y)))

def retractInputs (i : Nat) := arr (pathType i) (retractType i)
def sortTerm (i : Nat) := signature i lam fun a m j _ _ c s b _ => sort i a m j c s b
def sortType (i : Nat) := signature i piT fun a m _ _ _ _ _ _ _ => arr a (arr a (triangle a m))

theorem sortTyped : Every .empty (sortTerm 0).read (sortType 0).read :=
  verified (t := sortTerm 0) (a := sortType 0) 80 (by unfold derivable; decide +kernel)

theorem retractBodyTyped :
    Every .empty (retractBody 0).read (retractInputs 0).read :=
  verified (t := retractBody 0) (a := retractInputs 0) 80 (by unfold derivable; decide +kernel)
def proof := app (retractBody 0) (coordinatePath 0)

theorem proofTyped : Every .empty proof.read (retractType 0).read :=
  retractBodyTyped.app coordinatePathTyped
end Sorting
end RSTT.FlatParameters.Derivation
