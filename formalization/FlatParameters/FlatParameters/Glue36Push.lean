import FlatParameters.Glue36Section
import FlatParameters.FlatProduct

/-! Use the actual action of flat on the Boolean endpoint map. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace A4
def out (a : Form) := lam (flat a) fun z => unary .out z
def square (p m u v g : Form) := all p fun t => eq (app m (app v t)) (app g (app u t))
def sides (i b e q g : Form) :=
  all (arr i (U 0)) fun d => arr (app d b) (arr (app d e) (all q fun y => app d (app g y)))
def setup (k : Disjunction.Binder)
    (h : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (U 0) fun t => k (arr (bool t) i) fun m =>
  k (U 0) fun p => k (U 0) fun q => k (arr p q) fun u =>
  k (arr p (bool t)) fun v => k (arr q i) (h i b e t m p q u v)
def derivation := setup all fun i b e t m p q u v g =>
  arr (over i b e t m) (arr (square p m u v g) (arr (isEquiv p q u) (sides i b e q g)))
def derive := setup lam fun i b e t m p q u v g =>
  lam (over i b e t m) fun h => lam (square p m u v g) fun comm =>
  lam (isEquiv p q u) fun eqv => lam (arr i (U 0)) fun d =>
  lam (app d b) fun l => lam (app d e) fun r => lam q fun y =>
    let z := fst (app eqv y)
    let x := fst z
    let a := app m (app v x)
    let path := chain 0 i a (app g (app u x)) (app g y) (app comm x) (ap g (snd z))
    carry 0 i d a (Disjunction.four h d l r (app v x)) (app g y) path
theorem checked : Every .empty (derive 0) (derivation 0) :=
  validate (by unfold accepts; decide +kernel)

def mapped := unary .mapFlat edge
def test := square (flat twoPoints) edge mapped (out twoPoints) (out I)
def formula (z : Expr) :=
  Expr.two .ident (.two .app (edge 0) (.one .out z))
    (.one .out (.two .app (mapped 0) z))
def squareOp := Expr.bind .lam (flat twoPoints 0) (.bind .letFlat (.var 0)
  (.one .refl (.two .app (edge 0) (.var 0))))

open LICS.Mode
theorem formulaTyped {Γ : Env} {z : Expr} (hz : Judges Γ z (flat twoPoints 0)) :
    Judges Γ (formula z) (.univ 0) :=
  .ident (.basic .interval) ((edgeTyped Γ).applyFn (.out hz)) (.out ((Judges.mapFlat (edgeTyped _)).applyFn hz))
theorem testTyped (Γ : Env) : Judges Γ squareOp (test 0) := by
  let Δ := Γ.bind (flat twoPoints 0)
  have h : Judges Δ (.var 0) (flat twoPoints 0) := .here
  let Θ := Δ.snoc flat (twoPoints 0)
  have x : Judges (Θ.lock flat) (.var 0) (twoPoints 0) := Judges.top (bottom _)
  have q := formulaTyped (Judges.introFlat (g:=Θ) x)
  have v : Judges Θ (.var 0) (twoPoints 0) := x.fromLock
  have a := (edgeTyped Θ).app v
  have r := (Judges.refl a).conv q (.two (.two (.refl _) (.symm .extract))
    (.symm (.trans (.one .mapFlat) .extract)))
  have d : Judges Δ (.bind .letFlat (.var 0) (.one .refl (.two .app (edge 0) (.var 0))))
      (formula (.var 0)) :=
    Judges.letFlat (b:=formula (.var 0)) (LICS.Mode.refl plain) (twoTyped _)
      (formulaTyped (Γ:=Δ.bind (flat twoPoints 0)) .here) r h
  have a := (Judges.lam (Judges.flat (twoTyped _)) (Judges.out .here)).app h
  have j := (Judges.mapFlat (b:=I 0) (edgeTyped _)).applyFn h
  have c := (Judges.lam (Judges.flat (Judges.basic .interval)) (Judges.out .here)).app j
  exact .lam (.flat (twoTyped _))
    (d.conv (Judges.ident (.basic .interval) ((edgeTyped Δ).app a) c)
      (.two (.two (.refl _) (.symm .beta)) (.symm .beta)))
end A4

end RSTT.FlatParameters.Derivation.Glue36
