import FlatParameters.Families

/-! The global equivalence in Definition 16 at the first universe. -/
namespace RSTT.FlatParameters.Space
open TT LICS.Mode
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
variable {Γ : Env} {x h : Expr}

def square (x h : Expr) :=
  let a := FlatFiber.right (maps x) (forget x) h
  let b := Expr.one .flat (names x h)
  let c := Expr.one .flat (covariant x h)
  let d := Expr.one .flat (instances x h)
  let e := FlatFiber.right (families x) (underlying x) h
  Equiv.compose 1 1 a c e
    (Equiv.compose 1 1 a b c
      (FlatFiber.asInverse 1 1 (maps x) (base x) (forget x) h) (classify x h))
    (Equiv.compose 1 1 c d e
      (FlatEquiv.map 1 1 (covariant x h) (instances x h) (recover x h))
      (FlatFiber.asEquiv 1 1 (families x) (base x) (underlying x) h))

theorem squareTyped (hx : Judges (Γ.lock flat) x (.univ 1))
    (hh : Judges (Γ.lock flat) h (base x)) :
    Judges Γ (square x h)
      (equivType (FlatFiber.right (maps x) (forget x) h)
        (FlatFiber.right (families x) (underlying x) h)) := by
  have a := FlatFiber.rightTyped (mapsTyped hx) (baseTyped hx) (forgetTyped hx) hh
  have e := FlatFiber.rightTyped (familiesTyped hx) (baseTyped hx) (underlyingTyped hx) hh
  have c := covariantTyped hx hh
  have d := instancesTyped hx hh
  have u := FlatFiber.asInverseTyped (mapsTyped hx) (baseTyped hx) (forgetTyped hx) hh
  have v := FlatEquiv.mapTyped c d (recoverTyped hx hh)
  have w := FlatFiber.asEquivTyped (familiesTyped hx) (baseTyped hx) (underlyingTyped hx) hh
  exact Equiv.composeTyped a (.flat c) e
    (Equiv.composeTyped a (.flat (namesTyped hx hh)) (.flat c) u (classifyTyped hx hh))
    (Equiv.composeTyped (.flat c) (.flat d) e v w)

theorem wk_maps (x : Expr) : (maps x).wk 0 = maps (x.wk 0) := by
  rw [maps,wk_fn]; rfl

theorem wk_forget (x : Expr) : (forget x).wk 0 = forget (x.wk 0) := by
  simp only [wk_subst,forget,sub_post]; rfl

theorem wk_base (x : Expr) : (base x).wk 0 = base (x.wk 0) := by
  rw [base,wk_fn]; rfl

theorem wk_families (x : Expr) : (families x).wk 0 = families (x.wk 0) := by
  rw [families,Display.wk_total,wk_base,wk_property]; rfl

theorem wk_underlying (x : Expr) : (underlying x).wk 0 = underlying (x.wk 0) := by
  rw [underlying,Display.wk_fst,wk_base,wk_property]; rfl

def allNames (x : Expr) :=
  Descent.glue 1 (maps x) (families x) (base x) (forget x) (underlying x)
    (square (x.wk 0) (.var 0))

theorem allNamesTyped (hx : Judges (Γ.lock flat) x (.univ 1)) :
    Judges Γ (allNames x) (equivType (.one .flat (maps x)) (.one .flat (families x))) := by
  refine Descent.glueTyped (mapsTyped hx) (familiesTyped hx) (baseTyped hx)
    (forgetTyped hx) (underlyingTyped hx) ?_
  rw [wk_maps,wk_forget,wk_families,wk_underlying]
  apply squareTyped (hx.wkLock _ flat)
  rw [← wk_base]
  exact Judges.top (bottom _)

end RSTT.FlatParameters.Space
