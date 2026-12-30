import FlatParameters.CocartPull

namespace RSTT.FlatParameters.Cocart
open TT Products Transpose LICS.Mode
set_option maxRecDepth 38000
set_option maxHeartbeats 8400000
variable {Γ : Env} {a b e x y z p h f u : Expr} {i j k : Nat}

open Derivation.Promotion.DiagramTest
theorem subConditions (s : Sub) (x h : Expr) :
    sub s (conditions x h) = conditions (sub s x) (sub s h) := by
  simp only [conditions,dataOf,geometry,sub_pairOf,Categories.pointSimp,Display.sub_sections,
    constSub s (Categories.simplicialTyped .empty),subR,subInner,subGlobal]
theorem subBase (s : Sub) (x : Expr) : sub s (Space.base x) = Space.base (sub s x) := by
  simp only [Space.base,Space.universe₀,sub_fn,sub]
theorem subTests (s : Sub) (x : Expr) : sub s (tests x) = tests (sub s x) := by
  simp only [tests,sub,subBase,subConditions,sub_wk]; rfl
theorem subDisplayed (s : Sub) (x : Expr) : sub s (displayed x) = displayed (sub s x) := by
  rw [displayed, Display.sub_total,subBase,subTests]; rfl
theorem subMaps (s : Sub) (x : Expr) : sub s (Categories.maps x) = Categories.maps (sub s x) := by
  rw [Categories.maps,sub_fn,constSub s (Categories.categoryTyped .empty)]; rfl
theorem subFamily (s : Sub) (x f : Expr) :
    sub s (family x f) = family (sub s x) (sub s f) := by
  rw [family,sub_after,constSub s (Categories.objectsTyped .empty)]; rfl
def forget (x : Expr) := Display.fst (Space.base x) (tests x)
theorem forgetTyped (hx : Judges Γ x U) : Judges Γ (forget x) ((displayed x).fn (Space.base x)) :=
  Display.fstTyped (Space.baseTyped hx) (testsTyped hx)
theorem wkDisplayed (x : Expr) : (displayed x).wk 0 = displayed (x.wk 0) := by
  simp only [wk_subst,subDisplayed]
theorem wkForget (x : Expr) : (forget x).wk 0 = forget (x.wk 0) := by
  simp only [wk_subst,forget,Display.sub_fst,subBase,subTests]

def atMap (x : Expr) := Expr.bind .pi (Categories.maps x)
  (conditions (x.wk 0) (family (x.wk 0) (.var 0)))
def supply := Expr.bind .lam U (.bind .lam (Categories.maps (.var 0)) (read (.var 1) (.var 0)))
theorem subAtMap (s : Sub) (x : Expr) : sub s (atMap x) = atMap (sub s x) := by
  simp only [atMap,sub,subMaps,subConditions,subFamily,sub_wk]; rfl
theorem supplyTyped (Γ : Env) : Judges Γ supply (.bind .pi U (atMap (.var 0))) :=
  .lam (.typeU 1) (.lam (Categories.mapsTyped .here) (readTyped (Judges.here.wk _) .here))

theorem provide (hx : Judges Γ x U) (hf : Judges Γ f (Categories.maps x)) :
    Judges Γ (evaluate supply x f) (conditions x (family x f)) := by
  have v := (supplyTyped Γ).app hx
  rw [← sub_replace,subAtMap] at v
  change Judges Γ _ (atMap x) at v
  have k := v.app hf
  rw [← sub_replace,subConditions,subFamily,sub_replace,Expr.sub_wk] at k
  exact k

end RSTT.FlatParameters.Cocart
