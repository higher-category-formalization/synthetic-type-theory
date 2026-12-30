import FlatParameters.JoinCone
import FlatParameters.DisjunctionIntro

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000


/-! If the vertex no longer depends on the proof of P ∨ Q,
we can read the legs at the two different injections. -/

def merge :=
  lam (introType 0) fun intro => lam (truncation 0) fun trunc =>
  lam (U 0) fun p => lam (U 0) fun q => maps 0 lam p q fun a u v h =>
  lam a fun z => lam (arr (either p q) (cone p q a u v h z)) fun k =>
    let l := fst (two intro p q)
    let r := snd (two intro p q)
    let prop := fst (snd (app trunc (plus p q)))
    let b := lam p fun x => app (fst (app k (app l x))) x
    let c := lam q fun y => app (fst (snd (app k (app r y)))) y
    let s := lam p fun x => lam q fun y =>
      let w := app l x
      let cc := lam (either p q) fun j => app (fst (snd (app k j))) y
      let m := two (snd (snd (app k w))) x y
      let n := ap cc (two prop w (app r y))
      let d := chain 0 a z (app u x) (app v y) (app b x) (two h x y)
      chain 0 (eq z (app v y)) d (app cc w) (app c y) m n
    packCone p q a u v h z b c s

def mergeType := all (U 0) fun p => all (U 0) fun q => maps 0 all p q fun a u v h =>
  all a fun z =>
    let k := cone p q a u v h z
    arr (arr (either p q) k) k

def mergeInputs := arr (introType 0) (arr (truncation 0) mergeType)
theorem mergeChecked : Every .empty (merge 0) (mergeInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def mergeOp := evaluate (merge 0) (introOp 0) (.basic (.truncElim 0))

theorem mergeTyped (Γ : Env) : Judges Γ mergeOp (mergeType 0) := by
  have h : Judges Γ (merge 0) (mergeInputs 0) := mergeChecked.closed 0 Γ
  exact (h.app (introTyped Γ 0)).app (.basic (.truncElim 0))

end RSTT.FlatParameters.Derivation.Seam
