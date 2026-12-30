import FlatParameters.DecoratedReflection

/-! A path of underlying objects suffices when the second coordinate is a proposition. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Restricted
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

def mereOver (b d : Script) := piT b fun y => isProp (app d y)
def over (b d y z : Script) :=
  piT (app d y) fun v => piT (app d z) fun w =>
    path (pair (Vertical.full b d) y v) (pair (Vertical.full b d) z w)

def compareType (n : Nat) := piT (U n) fun b => piT (arr b (U n)) fun d =>
  arr (mereOver b d) (piT b fun y => piT b fun z => arr (path y z) (over b d y z))

def compare (n : Nat) := lam (U n) fun b => lam (arr b (U n)) fun d =>
  lam (mereOver b d) fun h => lam b fun y => lam b fun z => lam (path y z) fun p =>
    let a := app d y
    let k := lam a fun u => lam a fun v =>
      ap (lam a (pair (Vertical.full b d) y)) (bin (app h y) u v)
    elim n b y (lam b fun x => lam (path y x) fun _ => over b d y x) k z p

theorem compareTyped : Every .empty (compare 0).read (compareType 0).read :=
  verified (t := compare 0) (a := compareType 0) 72 (by unfold derivable; decide +kernel)

def extType (n : Nat) := piT (U n) fun b => piT (arr b (U n)) fun d =>
  let a := Vertical.full b d
  arr (mereOver b d) (piT a fun y => piT a fun z => arr (path (fst y) (fst z)) (path y z))

def extension (n : Nat) := lam (compareType n) fun lift =>
  lam (U n) fun b => lam (arr b (U n)) fun d =>
  let a := Vertical.full b d
  lam (mereOver b d) fun h => lam a fun y => lam a fun z =>
    let w := fun i j => arr (path (fst i) (fst j)) (path i j)
    split y (lam a fun i => w i z) (lam b fun x => lam (app d x) fun u =>
      split z (lam a (w (pair a x u))) (lam b fun x' => lam (app d x') fun v =>
        lam (path x x') fun p => bin (bin (bin (bin lift b d) h x) x' p) u v))
def extArgs (n : Nat) := arr (compareType n) (extType n)

theorem extensionTyped : Every .empty (extension 0).read (extArgs 0).read :=
  verified (t := extension 0) (a := extArgs 0) 80 (by unfold derivable; decide +kernel)

def lift := app (extension 0) (compare 0)
theorem liftReady : Every .empty lift.read (extType 0).read := extensionTyped.app compareTyped

end RSTT.FlatParameters.Derivation.Promotion.Restricted
