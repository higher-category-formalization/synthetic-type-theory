import FlatParameters.MarkAction

/-! Use the original curried function on the right. Function eta is not a raw conversion. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def uncurried (a d f : Script) := lam (sig a (app d)) fun t => bin f (fst t) (snd t)
def mapFamily (a d z : Script) := piT a fun i => arr (app d i) z

def inputs (n : Nat) (b : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  b (U n) fun a => b (arr a (U n)) fun d => b (U n) fun z =>
  b (mapFamily a d z) fun f => b a fun i => b (app d i) fun x =>
  b (centered (sig a (app d)) (pair (sig a (app d)) i x)) fun u =>
  b (app d i) fun y => b (path x y) (k a d z f i x u y)

def equation (a d f i u y p : Script) :=
  path (ap (uncurried a d f) (app u (pair (sig a (app d)) i y))) (ap (app f i) p)
def cornerType (n : Nat) := inputs n piT fun a d _ f i _ u y p => equation a d f i u y p

def cornerBody (n : Nat) := lam (selfType n) fun k =>
  inputs n lam fun a d _ f i x u y p =>
    let c := sig a (app d)
    let t := pair c i x
    let m := lam (app d i) fun w => lam (path x w) (equation a d f i u w)
    let base := ap (lam (path t t) (ap (uncurried a d f))) (app (bin k c t) u)
    elim n (app d i) x m base y p

def cornerInputs (n : Nat) := arr (selfType n) (cornerType n)
theorem cornerBodyTyped : Every .empty (cornerBody 0).read (cornerInputs 0).read :=
  verified (t := cornerBody 0) (a := cornerInputs 0) 80 (by unfold derivable; decide +kernel)


def corner := app (cornerBody 0) self
theorem cornerTyped : Every .empty corner.read (cornerType 0).read :=
  cornerBodyTyped.app selfTyped

end Segment
end RSTT.FlatParameters.Derivation
