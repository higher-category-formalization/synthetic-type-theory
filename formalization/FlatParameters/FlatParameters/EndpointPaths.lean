import FlatParameters.SelectionTest

/-! Recover a common starting path from two paths to the chosen basepoint, and conversely. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Vertical
open Script Sorting

def move (i : Nat) (a x y p z r : Script) :=
  transport i a (lam a fun w => path w z) x r y p

def link (i : Nat) (a x y z r q : Script) :=
  app (elim i a y (lam a fun w => lam (path y w) fun _ => arr (path x w) (path x y))
    (idF (path x y)) z q) r

def unlinkType (i : Nat) := piT (U i) fun a => piT a fun x => piT a fun y =>
  piT a fun z => piT (path x z) fun r => piT (path y z) fun q =>
    path (move i a x y (link i a x y z r q) z r) q
def unlink (i : Nat) := lam (U i) fun a => lam a fun x => lam a fun y =>
  lam a fun z => lam (path x z) fun r => lam (path y z) fun q =>
    let base := lam (path x y) fun v => elim i a x (lam a fun w => lam (path x w) fun h =>
      path (move i a x w h w h) (refl w)) (refl (refl x)) y v
    app (elim i a y (lam a fun w => lam (path y w) fun h =>
      piT (path x w) fun l => path (move i a x y (link i a x y w l h) w l) h)
      base z q) r

def relinkType (i : Nat) := piT (U i) fun a => piT a fun x => piT a fun y =>
  piT (path x y) fun p => piT a fun z => piT (path x z) fun r =>
    path (link i a x y z r (move i a x y p z r)) p
def relink (i : Nat) := lam (U i) fun a => lam a fun x => lam a fun y =>
  lam (path x y) fun p => lam a fun z => lam (path x z) fun r =>
    let base := elim i a x (lam a fun w => lam (path x w) fun l =>
      path (link i a x x w l l) (refl x)) (refl (refl x)) z r
    elim i a x (lam a fun w => lam (path x w) fun h =>
      path (link i a x w z r (move i a x w h z r)) h) base y p

theorem unlinkTyped : Every .empty (unlink 0).read (unlinkType 0).read :=
  verified (t := unlink 0) (a := unlinkType 0) 80 (by unfold derivable; decide +kernel)

theorem relinkTyped : Every .empty (relink 0).read (relinkType 0).read :=
  verified (t := relink 0) (a := relinkType 0) 80 (by unfold derivable; decide +kernel)



end Vertical
end RSTT.FlatParameters.Derivation
