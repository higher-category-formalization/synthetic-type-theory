import FlatParameters.MarkedSlot

/-! Orthogonality of the field of a marked gluing relative to a
chosen section of the lower matching problem. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow atEach familyMap)
set_option maxRecDepth 38000
set_option maxHeartbeats 9200000

def compatible (t w f h y r q v : Form) :=
  Form.sum (alongFiber t f h y) fun u =>
    Form.prod (app r (matched t w f (source t u))) (agreement t q v u)
def baseOk (t w g y r : Form) := app r (matched t w g y)
def desired (t w f g h y r m q v : Form) :=
  app r (sections t q (fields t w f g h y m q v))
def fieldData (b : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  slotData b fun t w f g h y m =>
  b (arr (U 0) (U 0)) fun s => b (predicate t) fun r =>
  b (arrow t) fun q => b (slots t f h y q) (body t w f g h y m s r q)
def whenZero := fieldData all fun t w f g h y m s r q v =>
  arr (constantRows t s r q) (arr (verticalRule t r w f g h y)
    (arr (simplePoints t w f g h y m s) (arr (baseOk t w g y r)
      (arr (compatible t w f h y r q v) (desired t w f g h y r m q v)))))
def zeroBody := lam agreementRule fun same => fieldData lam fun t w f g h y m s r q v =>
  lam (constantRows t s r q) fun trim => lam (verticalRule t r w f g h y) fun vert =>
  lam (simplePoints t w f g h y m s) fun sm => lam (baseOk t w g y r) fun base =>
  lam (compatible t w f h y r q v) fun k =>
    let d := fields t w f g h y m q v
    let u := fst k
    let e := fiberRow t w f g h y m u
    let sub := lam t fun i => two sm i (app u i)
    let p := four vert u base (fst (snd k)) m
    let c := five (six same t w f g h y) m q v u (snd (snd k))
    five trim d e sub p c

def general := fieldData all fun t w f g h y m s r q v => all (U 0) fun z =>
  arr (pointRule s) (arr (atEach t s f) (arr (atEach t s g) (arr (vertical t r)
    (arr (constantRows t s r q) (arr (descend t s r q z) (arr (baseOk t w g y r)
      (arr (arr z (compatible t w f h y r q v)) (desired t w f g h y r m q v))))))))
def generalBody := lam columnRule fun rowsOf => lam whenZero fun prev =>
  fieldData lam fun t w f g h y m s r q v => lam (U 0) fun z =>
  lam (pointRule s) fun point => lam (atEach t s f) fun sf => lam (atEach t s g) fun sg =>
  lam (vertical t r) fun vert => lam (constantRows t s r q) fun trim =>
  lam (descend t s r q z) fun down => lam (baseOk t w g y r) fun base =>
  lam (arr z (compatible t w f h y r q v)) fun choice =>
    let sm := three (six point t w f g h y) m sf sg
    let small := lam t fun i => lam (app q i) fun x => two sm i (two v i x)
    let p := two (six rowsOf t r w f g h) y vert
    let k := five (six prev t w f g h y) m s r q v
    let onZero := lam z fun o => five k trim p sm base (app choice o)
    three down (fields t w f g h y m q v) small onZero
def generalArgs := arr columnRule (arr whenZero general)

theorem zeroChecked : Every .empty (zeroBody 0) (arr agreementRule whenZero 0) :=
  validate (by unfold accepts; decide +kernel)
theorem generalChecked : Every .empty (generalBody 0) (generalArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def zeroOp := Expr.two .app (zeroBody 0) (agreementBody 0)
def generalOp := evaluate (generalBody 0) columnOp zeroOp
theorem zeroReady : Every .empty zeroOp (whenZero 0) := zeroChecked.app agreementChecked
theorem generalTyped (Γ : Env) : Judges Γ generalOp (general 0) := by
  have h : Judges Γ (generalBody 0) (generalArgs 0) := generalChecked.closed 0 Γ
  exact (h.app (columnTyped Γ)).app (RelativeGluing.specialize zeroReady Γ)
end RSTT.FlatParameters.Derivation.MarkedRows
