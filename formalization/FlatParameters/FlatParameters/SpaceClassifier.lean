import FlatParameters.LabelFiber

/-! Flat universality for the closed space code, indexed by a family.
The fiber on the name side is unique even without the flat restriction. -/
namespace RSTT.FlatParameters.Space
open TT LICS.Mode
variable {Γ : Env} {x h : Expr}

def uniqueName (x h : Expr) :=
  Test.pull 1 1 (names x h) (comparison x h) (Test.product 1 x amazing h unique)

theorem uniqueNameTyped (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn universe₀)) :
    Judges Γ (uniqueName x h) (Test.prop (names x h)) :=
  Test.pullTyped (namesTyped hx hh) (witnessesTyped hx hh) (comparisonTyped hx hh)
    (Test.productTyped hx (amazingTyped Γ) hh (amazingProp Γ))

def covariant (x h : Expr) := Display.powered x test h
def classify (x h : Expr) :=
  Equiv.compose 1 1 (.one .flat (names x h)) (.one .flat (witnesses x h))
    (.one .flat (covariant x h))
    (FlatEquiv.map 1 1 (names x h) (witnesses x h) (comparison x h))
    (Mixed.dependent 0 x universe₀ test h)

theorem covariantTyped (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn universe₀)) :
    Judges Γ (covariant x h) (.univ 1) :=
  Display.poweredTyped hx (testTyped Γ) hh

theorem classifyTyped (hx : Judges (Γ.lock flat) x (.univ 1))
    (hh : Judges (Γ.lock flat) h (x.fn universe₀)) :
    Judges Γ (classify x h)
      (equivType (.one .flat (names x h)) (.one .flat (covariant x h))) := by
  have a := namesTyped hx hh
  have b := witnessesTyped hx hh
  have c := covariantTyped hx hh
  have f := FlatEquiv.mapTyped a b (comparisonTyped hx hh)
  have g := Mixed.intervalSections hx (.typeU 0) (testTyped _) hh
  exact Equiv.composeTyped (.flat a) (.flat b) (.flat c) f g

end RSTT.FlatParameters.Space
