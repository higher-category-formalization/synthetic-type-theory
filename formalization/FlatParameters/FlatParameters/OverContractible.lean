import FlatParameters.Happly
import FlatParameters.TrianglePath

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace PointedRezk
open Script Sorting

def alongType (i : Nat) := piT (U i) fun a => piT (contr a) fun _ =>
  piT (arr a (U i)) fun d => piT a fun x => arr (app d x) (piT a (app d))
def along (i : Nat) := lam (U i) fun a => lam (contr a) fun k =>
  lam (arr a (U i)) fun d => lam a fun x => lam (app d x) fun w => lam a fun y =>
    let p := joinPath i a x (fst k) y
      (reversePath i a (fst k) x (app (snd k) x)) (app (snd k) y)
    transport i a d x w y p

def recoverType (i : Nat) := piT (U i) fun a => piT (U i) fun b => piT (arr a b) fun f =>
  arr (eqv a b f) (piT (arr b (U i)) fun d =>
    arr (piT a fun x => app d (app f x)) (piT b (app d)))

def recover (i : Nat) := lam (U i) fun a => lam (U i) fun b => lam (arr a b) fun f =>
  lam (eqv a b f) fun c => lam (arr b (U i)) fun d =>
    lam (piT a fun x => app d (app f x)) fun r => lam b fun y =>
      let z := fst (app c y)
      transport i b d (app f (fst z)) (app r (fst z)) y (snd z)

theorem alongTyped :
    Every .empty (along 0).read (alongType 0).read :=
  verified (t := along 0) (a := alongType 0) 80 (by unfold derivable; decide +kernel)
theorem recoverTyped :
    Every .empty (recover 0).read (recoverType 0).read :=
  verified (t := recover 0) (a := recoverType 0) 80 (by unfold derivable; decide +kernel)


end PointedRezk
end RSTT.FlatParameters.Derivation
