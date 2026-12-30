import FlatParameters.GlobalTag

/-! Changing the predicate on lifts, uniformly in both the line and the starting point. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 30000
set_option maxHeartbeats 7400000

namespace GlobalChoice
open Script Sorting
open SmallPower (apply5 thick)

def bySide (b s : Script) (j : Nat) := piT b fun u => arr (app s u) (U j)
def evaluation (b s a : Script) := piT b fun u => arr (app s u) (app a u)
def tags (s k p u : Script) := tag (app s u) (app k u) (app p u)
def atLine (s a k p u : Script) := piT (app a u) (tags s k p u)
def choices (b s a k p : Script) := piT b (atLine s a k p)
def consequence (b s p q : Script) :=
  piT b fun u => implies (app s u) (app p u) (app q u)
def mere (b s p : Script) :=
  piT b fun u => unique (app s u) (app p u)
def changeAll (b s a k q m w : Script) :=
  lam b fun u => lam (app a u) fun x =>
    change (app s u) (app k u) (app q u) x (app m u) (bin w u x)
def base (bind : Script → (Script → Script) → Script)
    (act : Script → Script → Script → Script → Script → Script → Script) :=
  bind (U 1) fun b => bind (arr b (U 0)) fun s => bind (arr b (U 0)) fun a =>
    bind (evaluation b s a) fun k => bind (bySide b s 0) fun p =>
    bind (bySide b s 1) (act b s a k p)
def descent (b s a k p q : Script) := arr (choices b s a k p) (consequence b s p q)
def hypotheses (bind : Script → (Script → Script) → Script)
    (act : Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  base bind fun b s a k p q =>
    bind (descent b s a k p q) fun f =>
    bind (consequence b s q p) (act b s a k p q f)
def forward (b s a k p q f : Script) := lam (choices b s a k p) fun w =>
  changeAll b s a k q (app f w) w
def backward (b s a k p q g : Script) := lam (choices b s a k q) (changeAll b s a k p g)
def update (s b p : Script) := piT b fun u => implies (app s u) (app p u) (app p u)
def via (j : Nat) (bind : Script → (Script → Script) → Script)
    (act : Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  bind (U 1) fun b => bind (arr b (U 0)) fun s => bind (arr b (U 0)) fun a =>
    bind (evaluation b s a) fun k => bind (bySide b s j) fun p =>
    bind (mere b s p) fun h => bind (update s b p) fun m =>
    bind (choices b s a k p) (act b s a k p h m)
def invariantType (j : Nat) := via j piT fun b s a k p _ m w =>
  path (changeAll b s a k p m w) w
def invariantArgs (j : Nat) := arr (tagEtaType j)
  (arr (extTypeAt 0 j) (arr (extTypeAt 1 j) (invariantType j)))
def invariant (j : Nat) := lam (tagEtaType j) fun preserve =>
  lam (extTypeAt 0 j) fun inner => lam (extTypeAt 1 j) fun outer =>
  via j lam fun b s a k p h m w =>
    let v := changeAll b s a k p m w
    apply5 outer b (lam b (atLine s a k p)) v w (lam b fun u =>
      apply5 inner (app a u) (lam (app a u) (tags s k p u)) (app v u) (app w u)
        (lam (app a u) fun x =>
          let e := bin (bin preserve (app s u) (app a u)) (app k u) (app p u)
          bin (bin e (app h u) (app m u)) x (bin w u x)))
theorem invariant0Checked : Every .empty (invariant 0).read (invariantArgs 0).read :=
  verified (t:=invariant 0) (a:=invariantArgs 0) 80 (by unfold derivable; decide +kernel)
theorem invariant1Checked : Every .empty (invariant 1).read (invariantArgs 1).read :=
  verified (t:=invariant 1) (a:=invariantArgs 1) 80 (by unfold derivable; decide +kernel)

def small := evaluate (.two .app (invariant 0).read (tagEta 0).read) extProof.read (Mixed.ext 0)
def large := evaluate (.two .app (invariant 1).read (tagEta 1).read) enlarge (shift 1 extProof.read)
theorem smallTyped (Γ : Env) : Judges Γ small (invariantType 0).read :=
  (((invariant0Checked.app smallEta).closed 0 Γ).app (funext.closed 0 Γ)).app (Mixed.extTyped Γ 0)
theorem largeTyped (Γ : Env) : Judges Γ large (invariantType 1).read :=
  (((invariant1Checked.app largeEta).closed 0 Γ).app (enlargeTyped Γ)).app
    (functionExtensionality Γ 1)

end GlobalChoice
end RSTT.FlatParameters.Derivation
