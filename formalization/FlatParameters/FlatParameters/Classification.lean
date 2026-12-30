import FlatParameters.Universality

/-! Abstract the flat base in the object theory itself. -/
namespace RSTT.FlatParameters.Space
open TT LICS.Mode
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

def comparisonType (x : Expr) := invertible (.one .flat (maps x))
  (.one .flat (families x)) (classifyMap x)
def principle := FlatPi.pi (.univ 1) (comparisonType (.var 0))
def proof16 := FlatPi.lam (.univ 1) (universal (.var 0))

theorem comparisonTypeTyped {Γ : Env} {x : Expr} (hx : Judges (Γ.lock flat) x (.univ 1)) :
    Judges Γ (comparisonType x) (.univ 1) :=
  invertibleTyped (.flat (mapsTyped hx)) (.flat (familiesTyped hx)) (.mapFlat (assignTyped hx))

theorem topBase (Γ : Env) :
    Judges ((Γ.snoc flat (.univ 1)).lock flat) (.var 0) (.univ 1) :=
  Judges.top (bottom _)

theorem principleTyped (Γ : Env) : Judges Γ principle (.univ 2) :=
  FlatPi.piTyped (.typeU _) (comparisonTypeTyped (topBase Γ))

theorem universalFamily (Γ : Env) : Judges Γ proof16 principle :=
  FlatPi.lamTyped (.typeU _) (comparisonTypeTyped (topBase Γ)) (universalTyped (topBase Γ))

end RSTT.FlatParameters.Space
