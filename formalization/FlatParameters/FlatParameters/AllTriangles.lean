import FlatParameters.InnerFamily

/-! Abstract the flat base in the four-condition classification,
using every triangle in the base for the inner condition. -/
namespace RSTT.FlatParameters.Triangle
open TT LICS.Mode
variable {Γ : Env} {x h : Expr}
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

def tests (x : Expr) := Expr.bind .lam (Space.base x) (conditions (x.wk 0) (.var 0))
def displayed (x : Expr) := Display.total (Space.base x) (tests x)

theorem testsTyped (hx : Judges Γ x (.univ 1)) :
    Judges Γ (tests x) ((Space.base x).fn (.univ 1)) := by
  apply Judges.lam (Space.baseTyped hx)
  have v := Judges.here (Γ:=Γ) (a:=Space.base x)
  rw [Space.wk_base] at v
  exact conditionsTyped (hx.wk _) v

theorem displayedTyped (hx : Judges Γ x (.univ 1)) : Judges Γ (displayed x) (.univ 1) :=
  Display.totalTyped (Space.baseTyped hx) (testsTyped hx)

def global (x : Expr) := Descent.classify 1 (Categories.maps x) (Space.base x) (Categories.forget x) (tests x)
  (classify (x.wk 0) (.var 0))

theorem globalTyped (hx : Judges (Γ.lock flat) x (.univ 1)) :
    Judges Γ (global x) (equivType (.one .flat (Categories.maps x)) (.one .flat (displayed x))) := by
  refine Descent.classifyTyped (Categories.mapsTyped hx) (Space.baseTyped hx)
    (Categories.forgetTyped hx) (testsTyped hx) ?_
  rw [Categories.wk_maps,Categories.wk_forget]
  have l := hx.wkLock (Space.base x) flat
  have z : Judges ((Γ.snoc flat (Space.base x)).lock flat) (.var 0) (Space.base (x.wk 0)) := by
    rw [← Space.wk_base]
    exact Judges.top (bottom _)
  have t := (testsTyped hx).lockFn (Space.base x) flat
  have v := t.applyFn (Judges.top (bottom _))
  exact (classifyTyped l z).conv (equivTyped (.flat (Categories.namesTyped l z)) (.flat v))
    (equivCongr (.refl _) (.one (Ext.familyBeta _ _).symm))

def forFlatBases := FlatPi.lam (.univ 1) (global (.var 0))
def statement := FlatPi.pi (.univ 1)
  (equivType (.one .flat (Categories.maps (.var 0))) (.one .flat (displayed (.var 0))))

theorem forFlatBasesTyped (Γ : Env) : Judges Γ forFlatBases statement := by
  have h := Space.topBase Γ
  exact FlatPi.lamTyped (.typeU _) (equivTyped (.flat (Categories.mapsTyped h)) (.flat (displayedTyped h)))
    (globalTyped h)

end RSTT.FlatParameters.Triangle
