import FlatParameters.Funext

/-! The type of contractions is a proposition. The first comparison
of paths cancels an explicit loop at the chosen center. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def isProp (a : Script) := piT a fun u => piT a (path u)

def cancelLoop (i : Nat) (a b y q : Script) :=
  elim i a b (lam a fun t => lam (path b t) fun p =>
    path (joinPath i a t b t (reversePath i a b t p) p) (refl t))
    (refl (refl b)) y q

def normalized (i : Nat) (a b h t : Script) :=
  joinPath i a b b t (reversePath i a b b (app h b)) (app h t)

def normalizeType (i : Nat) := piT (U i) fun a => piT a fun b =>
  piT (piT a (path b)) fun h => piT a fun t => piT (path b t) (path (normalized i a b h t))

def normalizePaths (i : Nat) := lam (U i) fun a => lam a fun b =>
  lam (piT a (path b)) fun h => lam a fun t => lam (path b t) fun p =>
  elim i a b (lam a fun z => lam (path b z) (path (normalized i a b h z)))
    (cancelLoop i a b b (app h b)) t p

def contractPropType (i : Nat) := piT (U i) fun a => isProp (contr a)

def contractionBody (i : Nat) := lam (normalizeType i) fun normal =>
  lam (extType i) fun ext => lam (U i) fun a =>
  let d := contr a
  lam d fun z => split z (lam d fun r => piT d (path r)) (lam a fun b =>
    let s := piT a (path b)
    lam s fun h =>
    let c := pair d b h
    let base := lam s fun k =>
      let lines := lam a fun t =>
        let m := app (app (app (app normal a) b) h) t
        let r := normalized i a b h t
        joinPath i (path b t) (app h t) r (app k t)
          (reversePath i (path b t) r (app h t) (app m (app h t))) (app m (app k t))
      let compare := app (app (app (app (app ext a) (lam a (path b))) h) k) lines
      ap (lam s (pair d b)) (asT compare (path h k))
    lam d fun w =>
      split w (lam d (path c)) (lam a fun y =>
        elim i a b (lam a fun v => lam (path b v) fun _ =>
          piT (piT a (path v)) fun k => path c (pair d v k))
          base y (app h y)))

def contractionInputs (i : Nat) :=
  arr (normalizeType i) (arr (extType i) (contractPropType i))

theorem normalizePathsTyped :
    Every .empty (normalizePaths 0).read (normalizeType 0).read :=
  verified (t := normalizePaths 0) (a := normalizeType 0) 80 (by unfold derivable; decide +kernel)
theorem contractionBodyTyped :
    Every .empty (contractionBody 0).read (contractionInputs 0).read :=
  verified (t := contractionBody 0) (a := contractionInputs 0) 80 (by unfold derivable; decide +kernel)

def contractProof := app (app (contractionBody 0) (normalizePaths 0)) extProof

theorem contractTyped : Every .empty contractProof.read (contractPropType 0).read :=
  (contractionBodyTyped.app normalizePathsTyped).app funext

end RSTT.FlatParameters.Derivation
