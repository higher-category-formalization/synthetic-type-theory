import FlatParameters.GlobalExt
import FlatParameters.Happly

/-! Contract families of based paths over a small domain and a large
codomain. The second coordinate of the total homotopy is carried over
the eta path of the first coordinate. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT Script
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Large
def weak := lam (extTypeAt 0 1) fun ext =>
  lam (U 0) fun x => lam (arr x (U 1)) fun p =>
  lam (piT x fun a => contr (app p a)) fun c =>
    let z := lam x fun a => fst (app c a)
    let t := piT x (app p)
    pair (contr t) z (lam t fun f =>
      SmallPower.apply5 ext x p z f (lam x fun a => app (snd (app c a)) (app f a)))
def weakArgs := arr (extTypeAt 0 1) (weakTypeAt 0 1)
theorem weakChecked : Every .empty weak.read weakArgs.read :=
  verified (t:=weak) (a:=weakArgs) 65 (by unfold derivable; decide +kernel)
def weakOp := Expr.two .app weak.read GlobalChoice.enlarge
theorem weakTyped (Γ : Env) : Judges Γ weakOp (weakTypeAt 0 1).read :=
  (weakChecked.closed 0 Γ).app (GlobalChoice.enlargeTyped Γ)

def liftType := piT (U 1) fun a => piT (U 0) fun b =>
  piT (arr a (arr b (U 1))) fun p => piT a fun x => piT a fun y =>
  arr (path x y) (piT (displayFn b p y) (liftResult a b p x y))
def liftPair := lam (U 1) fun a => lam (U 0) fun b =>
  lam (arr a (arr b (U 1))) fun p => lam a fun x => lam a fun y =>
  lam (path x y) fun q =>
  let d := sig a (displayFn b p)
  let k := displayFn b p x
  let m := lam a fun t => lam (path x t) fun _ =>
    piT (displayFn b p t) (liftResult a b p x t)
  let base := lam k fun h =>
    pair (liftResult a b p x x h) h (ap (lam k (pair d x)) (eta h))
  elim 1 a x m base y q
theorem liftChecked : Every .empty liftPair.read liftType.read :=
  verified (t:=liftPair) (a:=liftType) 65 (by unfold derivable; decide +kernel)

def collectAt := piT (U 0) fun a => piT (arr a (U 1)) fun p =>
  piT (familyType 1 a p) fun q => arr (contr (combine a p q)) (contr (collect a p q))
def gather := lam liftType fun lift =>
  lam (U 0) fun a => lam (arr a (U 1)) fun p =>
  lam (familyType 1 a p) fun q =>
  let e := combine a p q
  let b := collect a p q
  let d := piT a (app p)
  let pred := lam d fun f => lam a fun x => app (app q x) (app f x)
  let gather := lam e fun s =>
    pair b (lam a fun x => fst (app s x)) (lam a fun x => snd (app s x))
  lam (contr e) fun c =>
  let center := app gather (fst c)
  pair (contr b) center (lam b fun z =>
    split z (lam b (path center)) (lam d fun f =>
      lam (rearrange a q f) fun h =>
        let ef := lam a (app f)
        let k := app (app (app lift d) a) pred
        let w := app (app (app (app k ef) f) (eta f)) h
        let t := lam a fun x =>
          pair (sig (app p x) (app (app q x))) (app f x) (app (fst w) x)
        joinPath 1 b center (app gather t) (pair b f h)
          (ap gather (app (snd c) t)) (snd w)))
def gatherArgs := arr liftType collectAt
theorem gatherChecked : Every .empty gather.read gatherArgs.read :=
  verified (t:=gather) (a:=gatherArgs) 80 (by unfold derivable; decide +kernel)
def gatherOp := app gather liftPair
theorem gatherReady : Every .empty gatherOp.read collectAt.read :=
  gatherChecked.app liftChecked

end Large
end RSTT.FlatParameters.Derivation.HomLocality
