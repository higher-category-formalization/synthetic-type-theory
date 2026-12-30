import FlatParameters.EdgeRestriction

/-! Clip a parameter into a subobject when the mark at the parameter
supplies a mark at its image. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

def fullMarks (i w a x : Form) := all i fun j => mark (app w j) a x
def props (i w : Form) := all i fun j => mere (app w j)
def clipData (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k (arrow i) fun w => k (arrow i) fun v =>
  k (props i w) fun u => k (props i v) fun s =>
  k (arr i i) fun f => k (all i fun j => app v (app f j)) fun c =>
  k (all i fun j => arr (app v j) (eq (app f j) j)) fun r =>
  k (all i fun j => arr (app w j) (app w (app f j))) fun t =>
  k (U 0) (body i w v u s f c r t)
def clipRule := clipData all fun i w v _ _ _ _ _ _ a =>
  all a fun x => retract (partialMarks i w v a x) (fullMarks i w a x)
def clipBody := lam GluingHorn.fe fun ext => lam comparisonRule fun comp =>
  clipData lam fun i w v u s f c r t a => lam a fun x =>
    let p := partialMarks i w v a x
    let q := fullMarks i w a x
    let l := lam p fun z => lam i fun j =>
      weaken (app w j) a x (two z (app f j) (app c j)) (app t j)
    let g := lam q fun z => lam i fun j => const (app v j) (app z j)
    let k := lam p fun z =>
      let forEach := lam i fun j =>
        let b := app v j
        let y := mark (app w j) a x
        let h := six comp i w v a x z
        let step := lam b fun a₀ =>
          let e := back 0 i (app f j) j (two r j a₀)
          two (six h j a₀ (app u j) (app s j) (app f j) e) (app c j) (app t j)
        five ext b (const b y) (const b (app (app l z) j)) (app z j) step
      five ext i (lam i fun j => arr (app v j) (mark (app w j) a x)) (app g (app l z)) z forEach
    put p q l g k
def clipArgs := arr GluingHorn.fe (arr comparisonRule clipRule)
theorem clipChecked : Every .empty (clipBody 0) (clipArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def clipOp := evaluate (clipBody 0) extProof.read comparisonOp
theorem clipReady : Every .empty clipOp (clipRule 0) :=
  (clipChecked.app GluingHorn.feTyped).app comparisonReady

def nestRule := all (U 0) fun i => all (arrow i) fun w => all (arrow i) fun v =>
  arr (props i w) (all (U 0) fun z =>
  arr (all i fun j => arr (app v j) (arr z (app w j))) (all (U 0) fun a => all a fun x =>
    retract (partialMarks i w v a x) (partialMarks i w v (mark z a x) (origin z a x))))
def nestBody := lam product fun prod => lam factors fun ret =>
  lam (U 0) fun i => lam (arrow i) fun w => lam (arrow i) fun v =>
  lam (props i w) fun u => lam (U 0) fun z =>
  lam (all i fun j => arr (app v j) (arr z (app w j))) fun h =>
  lam (U 0) fun a => lam a fun x =>
    let d := fun j => mark (app w j) a x
    let e := fun j => nested z (app w j) a x
    let p := lam i fun j => arr (app v j) (d j)
    let q := lam i fun j => arr (app v j) (e j)
    let k := lam i fun j =>
      let b := app v j
      let step := lam b fun y => six ret z (app w j) (app u j) (two h j y) a x
      four prod b (const b (d j)) (const b (e j)) step
    four prod i p q k
def nestArgs := arr product (arr factors nestRule)
theorem nestChecked : Every .empty (nestBody 0) (nestArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def nestOp := evaluate (nestBody 0) productOp factorsOp
theorem nestReady : Every .empty nestOp (nestRule 0) :=
  (nestChecked.app productReady).app factorsReady

end RSTT.FlatParameters.Derivation.EdgeComposition
