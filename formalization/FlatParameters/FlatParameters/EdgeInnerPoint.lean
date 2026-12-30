import FlatParameters.EdgeInnerSupport
import FlatParameters.GlobalPredicate

/-! A fixed value is contractible on the marked face, so the remaining face is a locality test. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition.Inner
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (orth rows slice)
open MarkDistribution (mark)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


open GluingHorn (fe qi pairRule)

def center (q a x : Form) := pair (mark q a x) x (const q (refl x))
def contractRule := all (U 0) fun q => all (U 0) fun a => all a fun x =>
  arr (mere q) (arr q (contr (mark q a x)))
def contractBody := lam fe fun ext => lam pairRule fun pairs =>
  lam (U 0) fun q => lam (U 0) fun a => lam a fun x => lam (mere q) fun m => lam q fun v =>
    let t := mark q a x
    let d := lam a fun y => arr q (eq y x)
    let k := lam a fun y => lam (eq y x) fun e =>
      let r := lam a fun z => lam (eq y z) fun u =>
        eq (center q a z) (pair (mark q a z) y (const q u))
      induction 0 a y r (refl (center q a y)) x e
    let l := lam a fun y => lam (arr q (eq y x)) fun s =>
      let b := const q (app s v)
      let j := five ext q (const q (eq y x)) b s
        (lam q fun z => ap s (two m v z))
      let e := ap (lam (arr q (eq y x)) (pair t y)) j
      chain 0 t (center q a x) (pair t y b) (pair t y s) (two k y (app s v)) e
    pair (contr t) (center q a x) (four pairs a d (lam t (eq (center q a x))) l)
def contractArgs := arr fe (arr pairRule contractRule)

def trivialRule := all (U 0) fun r => all (U 0) fun a => arr (contr a) (TT.localAt r a)
def trivialBody := lam qi fun inv => lam fe fun ext =>
  lam (U 0) fun r => lam (U 0) fun a => lam (contr a) fun c =>
    let f := lam a (const r)
    let g := const (arr r a) (fst c)
    let l := lam a fun y => app (snd c) y
    let p := lam (arr r a) fun s =>
      five ext r (const r a) (const r (fst c)) s (lam r fun j => app (snd c) (app s j))
    six inv a (arr r a) f g l p
def trivialArgs := arr qi (arr fe trivialRule)

def trueRule := all (U 0) fun r => all (U 0) fun a => arr (mere r) (arr r (TT.localAt r a))
def trueBody := lam qi fun inv => lam fe fun ext =>
  lam (U 0) fun r => lam (U 0) fun a => lam (mere r) fun m => lam r fun v =>
    let f := lam a (const r)
    let g := lam (arr r a) fun s => app s v
    let l := lam a refl
    let p := lam (arr r a) fun s =>
      five ext r (const r a) (const r (app s v)) s (lam r fun j => ap s (two m v j))
    six inv a (arr r a) f g l p
def trueArgs := arr qi (arr fe trueRule)
theorem contractChecked : Every .empty (contractBody 0) (contractArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def contractionOp := evaluate (contractBody 0) extProof.read GluingHorn.pairElim.read
theorem contractionReady : Every .empty contractionOp (contractRule 0) :=
  (contractChecked.app GluingHorn.feTyped).app GluingHorn.pairChecked

theorem trivialChecked : Every .empty (trivialBody 0) (trivialArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def trivialOp := evaluate (trivialBody 0) (qinvRule 0).read extProof.read
theorem trivialTyped (Γ : Env) : Judges Γ trivialOp (trivialRule 0) := by
  have a : Judges Γ (trivialBody 0) (trivialArgs 0) := trivialChecked.closed 0 Γ
  exact (a.app (qinv Γ 0)).app (GluingHorn.feTyped.closed 0 Γ)

theorem trueChecked : Every .empty (trueBody 0) (trueArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def trueOp := evaluate (trueBody 0) (qinvRule 0).read extProof.read
theorem trueTyped (Γ : Env) : Judges Γ trueOp (trueRule 0) := by
  have a : Judges Γ (trueBody 0) (trueArgs 0) := trueChecked.closed 0 Γ
  exact (a.app (qinv Γ 0)).app (GluingHorn.feTyped.closed 0 Γ)

end RSTT.FlatParameters.Derivation.EdgeComposition.Inner
