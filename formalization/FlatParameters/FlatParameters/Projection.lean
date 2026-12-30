import FlatParameters.Script
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script
def projectTypeAt (i j : Nat) := piT (U i) fun a => piT (arr a (U j)) fun p =>
  arr (piT a fun x => contr (app p x)) (eqv (sig a (app p)) a (projection a p))

def projectAt (i j : Nat) := lam (U i) fun a => lam (arr a (U j)) fun p =>
  lam (piT a fun x => contr (app p x)) fun c =>
  let e := sig a (app p)
  let f := projection a p
  let b := fiberT e f
  let mk := fun x u => pair e x u
  let center := fun y => pair (b y) (mk y (fst (app c y))) (refl y)
  lam a fun y => pair (contr (b y)) (center y) (lam (b y) fun z =>
    split z (lam (b y) fun t => path (center y) t) (lam e fun w =>
      split w (lam e fun t => piT (path (app f t) y) fun q =>
        path (center y) (pair (b y) t q))
        (lam a fun x => lam (app p x) fun u => lam (path (app f (mk x u)) y) fun q =>
          elim i a x (lam a fun v => lam (path x v) fun r =>
            path (center v) (pair (b v) (mk x u) r))
            (ap (lam (app p x) fun t => pair (b x) (mk x t) (refl x)) (app (snd (app c x)) u))
            y q)))

def projectType (i : Nat) := projectTypeAt i i
def project (i : Nat) := projectAt i i

theorem projectTyped :
    Every .empty (project 0).read (projectType 0).read :=
  verified (t := project 0) (a := projectType 0) 80 (by unfold derivable; decide +kernel)
end RSTT.FlatParameters.Derivation
