import FlatParameters.LocalVertical

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Vertical
open Script Sorting

def undec (i : Nat) (t b r d z : Script) :=
  let j := project t b r d
  lam (over t b r d z) fun v =>
    pair (fiberT t r (fst z)) (fst (fst v)) (elim i (full b d) (app j (fst v))
      (lam (full b d) fun y => lam (path (app j (fst v)) y) fun _ =>
        path (app r (fst (fst v))) (fst y)) (refl (app r (fst (fst v)))) z (snd v))

def downType (i : Nat) := params i piT fun t b r d z =>
  arr (over t b r d z) (fiberT t r (fst z))

def down (i : Nat) := params i lam (undec i)

def retraction (f k t b r d z : Script) :=
  piT (fiberT t r (fst z)) fun v => path (app (act k t b r d z) (app (act f t b r d z) v)) v

def retractionType (i : Nat) (f k : Script) := params i piT (retraction f k)
def atReflexivity (f k t b r d x u : Script) :=
  let z := pair (full b d) (app r x) u
  let v := pair (fiberT t r (app r x)) x (refl (app r x))
  path (app (act k t b r d z) (app (act f t b r d z) v)) v
def atReflType (i : Nat) (f k : Script) := piT (U i) fun t => piT (U i) fun b =>
  piT (arr t b) fun r => piT (arr b (U i)) fun d =>
    piT t fun x => piT (app d (app r x)) (atReflexivity f k t b r d x)

def retractionBody (i : Nat) := lam (decType i) fun f => lam (downType i) fun k =>
  lam (atReflType i f k) fun h =>
  params i lam fun t b r d z =>
    let aim := retraction f k t b r d
    let goal := fun x y p =>
      let v := pair (fiberT t r y) x p
      piT (app d y) fun u =>
        let m := pair (full b d) y u
        path (app (act k t b r d m) (app (act f t b r d m) v)) v
    split z (lam (full b d) aim)
      (lam b fun y => lam (app d y) fun u =>
        let w := fiberT t r y
        lam w fun v => split v (lam w fun s =>
          let m := pair (full b d) y u
          path (app (act k t b r d m) (app (act f t b r d m) s)) s)
          (lam t fun x => lam (path (app r x) y) fun p =>
            app (elim i b (app r x) (lam b fun l => lam (path (app r x) l) (goal x l))
              (act h t b r d x) y p) u))

def retractionInputs (i : Nat) := piT (decType i) fun f => piT (downType i) fun k =>
  arr (atReflType i f k) (retractionType i f k)

theorem downTyped : Every .empty (down 0).read (downType 0).read :=
  verified (t := down 0) (a := downType 0) 80 (by unfold derivable; decide +kernel)

theorem retractionBodyTyped : Every .empty (retractionBody 0).read (retractionInputs 0).read :=
  verified (t := retractionBody 0) (a := retractionInputs 0) 80 (by unfold derivable; decide +kernel)



end Vertical
end RSTT.FlatParameters.Derivation
