import FlatParameters.BoundaryRetraction

/-! Contractibility of the lifted fiber implies that of the original fiber at this point. The retraction uses based J on the boundary path. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Vertical
open Script Sorting

def witnessType (i : Nat) := atReflType i (dec i) (down i)
def reducedType (i : Nat) := piT (U i) fun t => piT (U i) fun b =>
  piT (arr t b) fun r => piT (arr b (U i)) fun d =>
    piT t fun x => piT (app d (app r x)) fun _ =>
      let k := pair (fiberT t r (app r x)) x (refl (app r x))
      path k k
def witness (i : Nat) := lam (U i) fun t => lam (U i) fun b =>
  lam (arr t b) fun r => lam (arr b (U i)) fun d =>
    lam t fun x => lam (app d (app r x)) fun _ =>
      refl (pair (fiberT t r (app r x)) x (refl (app r x)))

def reflectionType (i : Nat) := params i piT fun t b r d z =>
  arr (contr (over t b r d z)) (contractionGoal t r z)
def reflectionInputs (i : Nat) := piT (decType i) fun f =>
  piT (downType i) fun k => arr (retractionType i f k) (reflectionType i)

def reflectionBody (i : Nat) := lam (decType i) fun f =>
  lam (downType i) fun k => lam (retractionType i f k) fun m =>
  params i lam fun t b r d z =>
    let v := over t b r d z
    let e := fiberT t r (fst z)
    let l := act f t b r d z
    let g := act k t b r d z
    let h := act m t b r d z
    lam (contr v) fun c =>
      pair (contr e) (app g (fst c)) (lam e fun y =>
        joinPath i e (app g (fst c)) (app g (app l y)) y
          (ap g (app (snd c) (app l y))) (app h y))

theorem witnessTypeTyped : Every .empty (witnessType 0).read (level 0).read :=
  verified (t := witnessType 0) (a := level 0) 80 (by unfold derivable; decide +kernel)

theorem witnessTyped : Every .empty (witness 0).read (reducedType 0).read :=
  verified (t := witness 0) (a := reducedType 0) 80 (by unfold derivable; decide +kernel)

theorem reflectionBodyTyped : Every .empty (reflectionBody 0).read (reflectionInputs 0).read :=
  verified (t := reflectionBody 0) (a := reflectionInputs 0) 80 (by unfold derivable; decide +kernel)


theorem witnessBeta : Every .empty (witness 0).read (witnessType 0).read :=
  witnessTyped.conv witnessTypeTyped ((conversion _ _ 125).get (by decide +kernel)).down

def retract := app (bin (retractionBody 0) (dec 0) (down 0)) (witness 0)
def reflectProof := app (bin (reflectionBody 0) (dec 0) (down 0)) retract

theorem retractTyped : Every .empty retract.read (retractionType 0 (dec 0) (down 0)).read :=
  ((retractionBodyTyped.app decTyped).app downTyped).app witnessBeta

theorem reflectTyped : Every .empty reflectProof.read (reflectionType 0).read :=
  ((reflectionBodyTyped.app decTyped).app downTyped).app retractTyped

end Vertical
end RSTT.FlatParameters.Derivation
