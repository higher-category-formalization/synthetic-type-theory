import FlatParameters.RelativeAbove

namespace RSTT.FlatParameters.Derivation.Relative.Lattice
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 20000
set_option maxHeartbeats 4400000

/-! Instantiate each lattice calculation using the actual interval. -/

def meet := constant .meet
def join := constant .join
def I := Form.I
def b := Form.lo
def e := Form.hi

def base (f : Expr) := Expr.two .app
  (evaluate (shapeArgs f) (.basic .orderUnique) (.basic .leSelf)) (.basic .join)

def atMeet := Expr.two .app (evaluate (meetHigh 0) (I 0) (e 0)) (meet 0)
def meetH := evaluate atMeet (.basic .leTop) (.basic .meetComm)
theorem meetHTyped (Γ : Env) : Judges Γ meetH (topMeet I e meet 0) := by
  have h : Judges Γ (meetHigh 0) (meetHighType 0) := meetHighChecked.closed 0 Γ
  exact ((((h.app (.basic .interval)).app (.basic .hi)).app (.basic .meet)).app
    (.basic .leTop)).app (.basic .meetComm)

def both (f : Expr) := evaluate (.two .app f (I 0)) (meet 0) (join 0)
def addEnds (f : Expr) (x : Form) := evaluate (evaluate f (I 0) (x 0)) (meet 0) (join 0)

def joinB := evaluate (evaluate (addEnds (bottom 0) b) (.basic .botLe) (.basic .meetComm))
  (.basic .joinComm) (.basic .joinAbsorb)
theorem joinBTyped (Γ : Env) : Judges Γ joinB (bottomJoin I b join 0) := by
  have h : Judges Γ (bottom 0) (bottomType 0) := bottomChecked.closed 0 Γ
  exact (((((((h.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app
    (.basic .join)).app (.basic .botLe)).app (.basic .meetComm)).app (.basic .joinComm)).app
    (.basic .joinAbsorb)

def joinH := evaluate (addEnds (high 0) e) meetH (.basic .joinAbsorb)
theorem joinHTyped (Γ : Env) : Judges Γ joinH (topJoin I e join 0) := by
  have h : Judges Γ (high 0) (highType 0) := highChecked.closed 0 Γ
  exact (((((h.app (.basic .interval)).app (.basic .hi)).app (.basic .meet)).app
    (.basic .join)).app (meetHTyped Γ)).app (.basic .joinAbsorb)

def selfJoin := evaluate (both (repeatSelf 0)) (.basic .leSelf) (.basic .joinAbsorb)
theorem selfJoinTyped (Γ : Env) : Judges Γ selfJoin (reflexive I join 0) := by
  have h : Judges Γ (repeatSelf 0) (selfType 0) := selfChecked.closed 0 Γ
  exact ((((h.app (.basic .interval)).app (.basic .meet)).app
    (.basic .join)).app (.basic .leSelf)).app (.basic .joinAbsorb)

def twice := evaluate (evaluate (appendTwice 0) (I 0) (join 0)) selfJoin (.basic .joinAssoc)
theorem twiceTyped (Γ : Env) : Judges Γ twice (repeatJoin I join 0) := by
  have h : Judges Γ (appendTwice 0) (appendType 0) := appendChecked.closed 0 Γ
  exact (((h.app (.basic .interval)).app (.basic .join)).app (selfJoinTyped Γ)).app
    (.basic .joinAssoc)

def aboveOp := evaluate (both (raise 0)) (.basic .meetAssoc) (.basic .meetAbsorb)
theorem aboveTyped (Γ : Env) : Judges Γ aboveOp (above I meet join 0) := by
  have h : Judges Γ (raise 0) (raiseType 0) := raiseChecked.closed 0 Γ
  exact ((((h.app (.basic .interval)).app (.basic .meet)).app
    (.basic .join)).app (.basic .meetAssoc)).app (.basic .meetAbsorb)

end RSTT.FlatParameters.Derivation.Relative.Lattice
