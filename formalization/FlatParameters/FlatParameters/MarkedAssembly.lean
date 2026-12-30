import FlatParameters.MarkedExpansion

/-! Assemble all marked fibers before specializing the test to the
diagonal of the triangle. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (familyMap arrow atEach sumRule)
open GlueLift (whole pullBack)
set_option maxRecDepth 39000
set_option maxHeartbeats 10600000

def families (t q : Form) (b : Disjunction.Binder) (body : Form → Form → Form → Form → Form) :=
  b (arrow t) fun f => b (arrow t) fun g => b (familyMap t f g) fun h =>
  b (whole t f g h q) (body f g h)
def allSlots (t w f h v r q z : Form) :=
  arr z (compatible t w f h (pullBack t v) r q (GlueLift.slots t v))
def matchRule (t w q z r s : Form) := families t q all fun f g h v =>
  arr (atEach t s f) (arr (atEach t s g) (arr (app r (base t w g v))
    (arr (allSlots t w f h v r q z) (app r (plane t w f g h q v)))))
def guided (t r s : Form) := all (arrow t) fun w => all (arrow t) fun q =>
  all (U 0) fun z => arr (openGate t s q z) (arr (cut t s r q) (matchRule t w q z r s))
def diagramRule := all (U 0) fun t => all (predicate t) fun r =>
  all (arr (U 0) (U 0)) fun s => arr (sumRule t r) (arr (vertical t r)
    (arr (gates t r) (arr (pointRule s) (guided t r s))))

def diagramBody := lam general fun assemble => lam assembled fun up =>
  lam restrictArgs fun restrictTo => lam descendArgs fun transfer =>
  lam (U 0) fun t => lam (predicate t) fun r => lam (arr (U 0) (U 0)) fun s =>
  lam (sumRule t r) fun total => lam (vertical t r) fun vert =>
  lam (gates t r) fun gateAt => lam (pointRule s) fun loc =>
  lam (arrow t) fun w => lam (arrow t) fun q => lam (U 0) fun z =>
  lam (openGate t s q z) fun access => lam (cut t s r q) fun cutAt =>
  families t q lam fun f g h v =>
    lam (atEach t s f) fun sf => lam (atEach t s g) fun sg =>
    lam (app r (base t w g v)) fun b => lam (allSlots t w f h v r q z) fun u =>
      let trim := five restrictTo t s r q cutAt
      let down := app (six transfer t s r q z gateAt) access
      let k := six assemble t w f g h (pullBack t v)
      let fields := lam (baseRows t w g (pullBack t v)) fun m =>
        let atPoint := six k m s r q (GlueLift.slots t v) z
        two (six atPoint loc sf sg vert trim down) b u
      five (six up t w f g h q) v r total b fields
def diagramArgs := arr general (arr assembled (arr restrictArgs (arr descendArgs diagramRule)))

theorem diagramChecked : Every .empty (diagramBody 0) (diagramArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def diagramOp := evaluate (evaluate (diagramBody 0) generalOp recoverOp) restrictOp descendOp
theorem diagramTyped (Γ : Env) : Judges Γ diagramOp (diagramRule 0) := by
  have h : Judges Γ (diagramBody 0) (diagramArgs 0) := diagramChecked.closed 0 Γ
  exact (((h.app (generalTyped Γ)).app (recoverTyped Γ)).app (restrictTyped Γ)).app
    (RelativeGluing.specialize descendReady Γ)

end RSTT.FlatParameters.Derivation.MarkedRows
