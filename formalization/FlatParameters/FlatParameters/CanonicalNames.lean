import FlatParameters.SpaceDescent

/-! The map sending a name to the pullback of the universal family.
Its witness is obtained by restriction of the decoder. -/
namespace RSTT.FlatParameters.Space
open TT
variable {Γ : Env} {x y f h u : Expr}
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

def restrict (x f u : Expr) := Expr.bind .lam x.power
  (.two .app (u.wk 0) (after (.basic .interval) (f.wk 0) (.var 0)))

theorem wk_covariant (x h : Expr) :
    (covariant x h).wk 0 = covariant (x.wk 0) (h.wk 0) := by
  simp only [wk_subst,sub_covariant]

theorem lineTyped (hu : Judges Γ u (covariant y h)) {z : Expr} (hz : Judges Γ z y.power) :
    Judges Γ (.two .app u z) (.two .app test (after (.basic .interval) h z)) := by
  have r := hu.app hz
  rw [Expr.subst,Expr.sub_wk,← sub_replace,sub_after,sub_replace (h.wk 0),Expr.sub_wk] at r
  exact r

theorem restricted (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn y))
    (hh : Judges Γ h (base y)) (hu : Judges Γ u (covariant y h)) :
    Judges Γ (restrict x f u) (covariant x (after x h f)) := by
  let w := x.power
  have z : Judges (Γ.bind w) (.var 0) (x.wk 0).power := by
    rw [← wk_power]; exact .here
  have k := hu.wk w
  rw [wk_covariant] at k
  have l := lineTyped k ((Judges.basic .interval).after (hf.wkFn w) z)
  have d := hx.after hh hf
  have t := (testTyped _).applyFn ((Judges.basic .interval).after (d.wkFn w) z)
  apply Judges.lam hx.power
  refine l.conv t (.two (.refl _) ?_)
  rw [wk_after]
  exact (afterAssoc _ _ _ _ _).symm

def pulled (x f : Expr) :=
  Expr.pack (families x) (after x decode f) (restrict x f decodeCovariance)

theorem pulledTyped (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (maps x)) :
    Judges Γ (pulled x f) (families x) := by
  have k := hx.after (decodeTyped _) hf
  refine .pack (familiesTyped hx) k ?_
  rw [Display.evalBeta]
  exact (restricted hx hf (decodeTyped _) (decoder _)).conv
    ((propertyTyped hx).applyFn k) (propertyBeta _ _).symm

def assign (x : Expr) := Expr.bind .lam (maps x) (pulled (x.wk 0) (.var 0))

theorem assignTyped (hx : Judges Γ x (.univ 1)) :
    Judges Γ (assign x) ((maps x).fn (families x)) := by
  apply Judges.lam (mapsTyped hx)
  rw [wk_families]
  apply pulledTyped (hx.wk _)
  rw [← wk_maps]
  exact .here

theorem assignBeta (x f : Expr) :
    Conv (twice (underlying x) (assign x) f) (.two .app (forget x) f) := by
  apply Conv.trans (.two (.refl _) Conv.beta)
  apply Conv.trans Conv.beta
  change Conv (.one .fst (Expr.subst 0 f (pulled (x.wk 0) (.var 0)))) _
  rw [pulled,Expr.subst,← sub_replace (after _ _ _),sub_after,sub_replace,Expr.sub_wk]
  exact .trans .fst (postBeta _ _ _ _).symm

end RSTT.FlatParameters.Space
