import FlatParameters.DecodedCategory
import FlatParameters.FlatClassifier

/-! Classification before promotion to cocartesian lifts. The target
keeps the complete space of coherent local lift structures. -/
namespace RSTT.FlatParameters.Categories
open TT Products Transpose LICS.Mode
variable {Γ : Env} {x h : Expr}
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def tests (x : Expr) := Expr.bind .lam (Space.base x) (four (x.wk 0) (.var 0))
def displayed (x : Expr) := Display.total (Space.base x) (tests x)
def maps (x : Expr) := x.fn TT.cat
def forget (x : Expr) := post x TT.cat TT.objects

theorem testsTyped (hx : Judges Γ x (.univ 1)) :
    Judges Γ (tests x) ((Space.base x).fn (.univ 1)) := by
  apply Judges.lam (Space.baseTyped hx)
  have v := Judges.here (Γ:=Γ) (a:=Space.base x)
  rw [Space.wk_base] at v
  exact fourTyped (hx.wk _) v

theorem displayedTyped (hx : Judges Γ x (.univ 1)) : Judges Γ (displayed x) (.univ 1) :=
  Display.totalTyped (Space.baseTyped hx) (testsTyped hx)

theorem mapsTyped (hx : Judges Γ x (.univ 1)) : Judges Γ (maps x) (.univ 1) :=
  hx.fn (categoryTyped Γ)

theorem forgetTyped (hx : Judges Γ x (.univ 1)) :
    Judges Γ (forget x) ((maps x).fn (Space.base x)) :=
  hx.post (categoryTyped Γ) (objectsTyped Γ)

theorem wk_maps (x : Expr) : (maps x).wk 0 = maps (x.wk 0) := by
  rw [maps,wk_fn,Expr.closed_wk _ 0 TT.cat_typed.scope]
  rfl

theorem wk_forget (x : Expr) : (forget x).wk 0 = forget (x.wk 0) := by
  simp only [wk_subst,forget,sub_post,constSub _ (categoryTyped .empty),constSub _ (objectsTyped .empty)]

def global (x : Expr) := Descent.classify 1 (maps x) (Space.base x) (forget x) (tests x)
  (classify (x.wk 0) (.var 0))

theorem globalTyped (hx : Judges (Γ.lock flat) x (.univ 1)) :
    Judges Γ (global x) (equivType (.one .flat (maps x)) (.one .flat (displayed x))) := by
  refine Descent.classifyTyped (mapsTyped hx) (Space.baseTyped hx)
    (forgetTyped hx) (testsTyped hx) ?_
  rw [wk_maps,wk_forget]
  have l := hx.wkLock (Space.base x) flat
  have z : Judges ((Γ.snoc flat (Space.base x)).lock flat) (.var 0) (Space.base (x.wk 0)) := by
    rw [← Space.wk_base]
    exact Judges.top (bottom _)
  have t := (testsTyped hx).lockFn (Space.base x) flat
  have v := t.applyFn (Judges.top (bottom _))
  exact (classifyTyped l z).conv (equivTyped (.flat (namesTyped l z)) (.flat v))
    (equivCongr (.refl _) (.one (Ext.familyBeta _ _).symm))

def universal := FlatPi.lam (.univ 1) (global (.var 0))
def statement := FlatPi.pi (.univ 1)
  (equivType (.one .flat (maps (.var 0))) (.one .flat (displayed (.var 0))))

theorem universalTyped (Γ : Env) : Judges Γ universal statement := by
  have h := Space.topBase Γ
  exact FlatPi.lamTyped (.typeU _) (equivTyped (.flat (mapsTyped h)) (.flat (displayedTyped h)))
    (globalTyped h)

end RSTT.FlatParameters.Categories
