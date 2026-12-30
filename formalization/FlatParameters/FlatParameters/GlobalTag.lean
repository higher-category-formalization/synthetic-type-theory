import FlatParameters.GlobalExt

/-! Replacing the proof on a marked lift preserves its full start path. The proof need not be in the same universe as the edge. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 30000
set_option maxHeartbeats 7400000

namespace GlobalChoice
open Script Sorting
open SmallPower (apply5 thick)

def tail (k p x f : Script) := prod (path (app k f) x) (app p f)
def tag (s k p x : Script) := sig s (tail k p x)
def record (s k p x f e h : Script) :=
  pair (tag s k p x) f (pair (tail k p x f) e h)
def change (s k q x m z : Script) :=
  record s k q x (fst z) (fst (snd z)) (bin m (fst z) (snd (snd z)))
def implies (s p q : Script) := piT s fun f => arr (app p f) (app q f)
def unique (s p : Script) := piT s fun f => isProp (app p f)
def params (j : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  bind (U 0) fun s => bind (U 0) fun a => bind (arr s a) fun k =>
  bind (arr s (U j)) fun p => bind (unique s p) fun h =>
  bind (implies s p p) fun m => bind a fun x => bind (tag s k p x) (body s a k p h m x)
def computed (s k p m x z : Script) := path (change s k p x m z) z
def tagEta (j : Nat) := params j lam fun s _ k p h m x z =>
  let t := tag s k p x
  let law := computed s k p m x
  split z (lam t law) (lam s fun f =>
    let d := tail k p x f
    let b := path (app k f) x
    lam d fun v => split v (lam d fun w => law (pair t f w))
      (lam b fun e => lam (app p f) fun a =>
        ap (lam (app p f) (record s k p x f e)) (bin (app h f) (bin m f a) a)))
def tagEtaType (j : Nat) := params j piT fun s _ k p _ m x z => computed s k p m x z
theorem smallEta : Every .empty (tagEta 0).read (tagEtaType 0).read :=
  verified (t:=tagEta 0) (a:=tagEtaType 0) 80 (by unfold derivable; decide +kernel)
theorem largeEta : Every .empty (tagEta 1).read (tagEtaType 1).read :=
  verified (t:=tagEta 1) (a:=tagEtaType 1) 80 (by unfold derivable; decide +kernel)

end GlobalChoice
end RSTT.FlatParameters.Derivation
