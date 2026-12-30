import FlatParameters.MarkedOver

/-! Recover the matching family of the glued edge from its base and
its relative field over each base section. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (atEach familyMap arrow glueAt indexed sumRule)
open GlueLift (whole pullBack)
open MarkDistribution (fibers)
set_option maxRecDepth 36000
set_option maxHeartbeats 8400000

def gluedData (b : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  b (U 0) fun t => b (arrow t) fun w => b (arrow t) fun f => b (arrow t) fun g =>
  b (familyMap t f g) fun h => b (arrow t) fun q => b (whole t f g h q) (body t w f g h q)
def base (t w g v : Form) := matched t w g (pullBack t v)
def relative (t w f g h q v : Form) :=
  lam t fun i =>
    let z := app v i
    let d := fibers (app f i) (app g i) (app h i)
    lam (MarkDistribution.mark (app w i) (app g i) (fst z))
      (MarkDistribution.field (app w i) (app q i) (app g i) d z)
def plane (t w f g h q v : Form) := matched t w (glueAt t f g h q) v
def expansion (t w f g h q v : Form) := indexed t (base t w g v) (relative t w f g h q v)

def expandType := gluedData all fun t w f g h q v =>
  Relative.links t (expansion t w f g h q v) (plane t w f g h q v)
def expandBody := lam MarkDistribution.displayRule fun law =>
  gluedData lam fun t w f g h q v => lam t fun i =>
    let d := fibers (app f i) (app g i) (app h i)
    let l := MarkDistribution.mark (app w i)
      (MarkDistribution.powerTotal (app q i) (app g i) d) (app v i)
    let r := MarkDistribution.display (app w i) (app q i) (app g i) d (app v i)
    back 1 (U 0) l r (five law (app w i) (app q i) (app g i) d (app v i))

def verticalTest (t w f g h q v r : Form) :=
  let y := pullBack t v
  all (baseRows t w g y) fun m => desired t w f g h y r m q (GlueLift.slots t v)
def assembled := gluedData all fun t w f g h q v =>
  all (predicate t) fun r => arr (sumRule t r) (arr (app r (base t w g v))
    (arr (verticalTest t w f g h q v r) (app r (plane t w f g h q v))))
def recoverBody := lam move fun shift => lam expandType fun cmp =>
  gluedData lam fun t w f g h q v =>
    lam (predicate t) fun r => lam (sumRule t r) fun total =>
    lam (app r (base t w g v)) fun b => lam (verticalTest t w f g h q v r) fun d =>
      let p := four total (base t w g v) (relative t w f g h q v) b d
      let e := app (six cmp t w f g h q) v
      six shift t r (expansion t w f g h q v) (plane t w f g h q v) e p
def recoverArgs := arr move (arr expandType assembled)

theorem expandChecked : Every .empty (expandBody 0) (arr MarkDistribution.displayRule expandType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem recoverChecked : Every .empty (recoverBody 0) (recoverArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def expandOp := Expr.two .app (expandBody 0) MarkDistribution.displayOp
def recoverOp := evaluate (recoverBody 0) moveOp expandOp
theorem expandTyped (Γ : Env) : Judges Γ expandOp (expandType 0) := by
  have h : Judges Γ (expandBody 0) (arr MarkDistribution.displayRule expandType 0) := expandChecked.closed 0 Γ
  exact h.app (MarkDistribution.displayTyped Γ)
theorem recoverTyped (Γ : Env) : Judges Γ recoverOp (assembled 0) := by
  have h : Judges Γ (recoverBody 0) (recoverArgs 0) := recoverChecked.closed 0 Γ
  exact (h.app (moveTyped Γ)).app (expandTyped Γ)
end RSTT.FlatParameters.Derivation.MarkedRows
