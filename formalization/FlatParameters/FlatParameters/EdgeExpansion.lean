import FlatParameters.EdgeHeight

/-! A restriction equivalence on sections marked at height zero
survives the addition of a parameter bounded by the height. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

def markedHeight (b o v d t : Form) := lam b fun y =>
  mark (eq (app v y) o) (app d y) (app t y)
def parameters (b i o m v d t : Form) := lam b fun y =>
  parameter i o m (app v y) (app d y) (app t y)
def expansion (i o m b r : Form) := all (arrow b) fun d => all (rows b d) fun t =>
  all (arr b i) fun v => arr (app r (markedHeight b o v d t))
    (app r (parameters b i o m v d t))

def expansionBody :=
  lam (U 0) fun b => lam (arrow (arrow b)) fun r =>
  lam (inherits b r) fun sub => lam (piRule b r) fun pi => lam (withMark b r) fun mk =>
  lam (U 0) fun i => lam i fun o => lam (GluingHorn.op i) fun m => lam (retraction i o m) fun ret =>
  lam (arrow b) fun d => lam (rows b d) fun t => lam (arr b i) fun v =>
  lam (app r (markedHeight b o v d t)) fun e =>
    let x := markedHeight b o v d t
    let y := lam b fun z => origin (eq (app v z) o) (app d z) (app t z)
    let p := lam i fun u => diagonal b x y (eq u o)
    let h := lam i fun u => four mk x y e (eq u o)
    let w := lam b fun z => repeated i o (app v z) (app d z) (app t z)
    let q := lam b fun z => three ret (app v z) (app d z) (app t z)
    four sub (parameters b i o m v d t) w q (three pi i p h)
def expansionArgs := all (U 0) fun b => all (arrow (arrow b)) fun r =>
  arr (inherits b r) (arr (piRule b r) (arr (withMark b r)
  (all (U 0) fun i => all i fun o => all (GluingHorn.op i) fun m =>
    arr (retraction i o m) (expansion i o m b r))))
theorem expansionChecked : Every .empty (expansionBody 0) (expansionArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def atExpansion := lam expansionArgs fun step =>
  lam (atMaps inherits) fun sub => lam (atMaps piRule) fun pi => lam (atMaps withMark) fun mk =>
  lam (U 0) fun i => lam i fun o => lam (GluingHorn.op i) fun m => lam (retraction i o m) fun ret =>
  lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun j =>
    let e := five step b (ortho a b j) (three sub a b j) (three pi a b j) (three mk a b j)
    four e i o m ret
def atExpansionArgs := arr expansionArgs (arr (atMaps inherits) (arr (atMaps piRule)
  (arr (atMaps withMark) (all (U 0) fun i => all i fun o => all (GluingHorn.op i) fun m =>
    arr (retraction i o m) (atMaps (expansion i o m))))))
theorem atExpansionChecked : Every .empty (atExpansion 0) (atExpansionArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def assembled := evaluate (evaluate (atExpansion 0) (expansionBody 0) inheritsOp) Limits.combine markOp
def expansionOp := evaluate (evaluate assembled (I 0) (lo 0)) (meet 0) lowerAt
theorem expansionTyped (Γ : Env) : Judges Γ expansionOp (atMaps (expansion I lo meet) 0) := by
  have k : Judges Γ (atExpansion 0) (atExpansionArgs 0) := atExpansionChecked.closed 0 Γ
  have z : Judges Γ (expansionBody 0) (expansionArgs 0) := expansionChecked.closed 0 Γ
  have e := (((k.app z).app (inheritsTyped Γ)).app (piTyped Γ)).app (markTyped Γ)
  exact (((e.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app (lowerAtTyped Γ)

end RSTT.FlatParameters.Derivation.EdgeComposition
