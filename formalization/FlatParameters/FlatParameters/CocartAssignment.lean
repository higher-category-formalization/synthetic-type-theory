import FlatParameters.CocartSubstitution

namespace RSTT.FlatParameters.Cocart
open TT Products Transpose LICS.Mode
set_option maxRecDepth 38000
set_option maxHeartbeats 8400000
variable {Γ : Env} {a b e x y z p h f u : Expr} {i j k : Nat}

theorem testsBeta (x h : Expr) :
    Conv (.two .app (tests x) h) (conditions x h) := by
  apply Conv.trans .beta
  rw [← sub_replace,subConditions,sub_replace,Expr.sub_wk]
  exact .refl _

def pulled (x f : Expr) := Expr.pack (displayed x) (family x f) (evaluate supply x f)
def assign (x : Expr) := Expr.bind .lam (Categories.maps x) (pulled (x.wk 0) (.var 0))
theorem pulledTyped (hx : Judges Γ x U) (hf : Judges Γ f (Categories.maps x)) :
    Judges Γ (pulled x f) (displayed x) := by
  have k := familyTyped hx hf
  refine .pack (displayedTyped hx) k ?_
  rw [Display.evalBeta]
  exact (provide hx hf).conv ((testsTyped hx).applyFn k) (testsBeta _ _).symm
theorem assignTyped (hx : Judges Γ x U) :
    Judges Γ (assign x) ((Categories.maps x).fn (displayed x)) := by
  apply Judges.lam (Categories.mapsTyped hx)
  rw [wkDisplayed]
  apply pulledTyped (hx.wk _)
  rw [← Categories.wk_maps]
  exact .here

theorem subPulled (s : Sub) (x f : Expr) :
    sub s (pulled x f) = pulled (sub s x) (sub s f) := by
  simp only [pulled,evaluate,sub,subDisplayed,subFamily,constSub _ (supplyTyped .empty)]
theorem subAssign (s : Sub) (x : Expr) : sub s (assign x) = assign (sub s x) := by
  simp only [assign,sub,subMaps,subPulled,sub_wk]; rfl
theorem wkAssign (x : Expr) : (assign x).wk 0 = assign (x.wk 0) := by
  simp only [wk_subst,subAssign]
theorem assignBeta (x f : Expr) :
    Conv (twice (forget x) (assign x) f) (.two .app (Categories.forget x) f) := by
  apply Conv.trans (.two (.refl _) Conv.beta)
  apply Conv.trans Conv.beta
  change Conv (.one .fst (Expr.subst 0 f (pulled (x.wk 0) (.var 0)))) _
  rw [← sub_replace,subPulled,sub_replace,Expr.sub_wk]
  exact .trans .fst (postBeta _ _ _ _).symm

def square (x h : Expr) := Descent.resolve 1 (Categories.maps x) (Space.base x)
  (Categories.forget x) (tests x) h (classify x h)
theorem squareTyped (hx : Judges (Γ.lock flat) x U)
    (hh : Judges (Γ.lock flat) h (Space.base x)) :
    Judges Γ (square x h)
      (equivType (FlatFiber.right (Categories.maps x) (Categories.forget x) h)
        (FlatFiber.right (displayed x) (forget x) h)) := by
  refine Descent.resolveTyped (Categories.mapsTyped hx) (Space.baseTyped hx)
    (Categories.forgetTyped hx) (testsTyped hx) hh ?_
  exact (classifyTyped hx hh).conv
    (equivTyped (.flat (Categories.namesTyped hx hh)) (.flat ((testsTyped hx).applyFn hh)))
    (equivCongr (.refl _) (.one (testsBeta _ _).symm))

end RSTT.FlatParameters.Cocart
