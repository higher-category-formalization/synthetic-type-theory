import FlatParameters.Triangle39Sides
import FlatParameters.Triangle39Set

/-! A family over the simplex is recovered from its extension as an internal path of functions. Evaluation keeps track of the pointwise retraction witness. -/
namespace RSTT.FlatParameters.Derivation.Triangle39
open TT
open RelativeGluing (Product sub_Product productTyped)
open Triangle (I shape first second shapeTyped)
set_option maxRecDepth 32000
set_option maxHeartbeats 3400000
set_option pp.maxSteps 1500
variable {Γ : Env} {x u a b i j z t p : Expr}
def returned (x z : Expr) := Expr.two .app (retract x) (.two .app (restrict x) z)

theorem returnedBeta (x z : Expr) :
    Conv (returned x z) (point x (.one .fst z) (project (.one .snd z))) :=
  .trans (.two (.refl _) (restrictBeta _ _)) (gridBeta _ _ _ _)

theorem backPullBeta (x a z : Expr) :
    Conv (.two .app (back x (pull x a)) z) (.two .app a (returned x z)) :=
  .trans (afterBeta _ _ _ _) (afterBeta _ _ _ _)

variable (hx : Judges Γ x (.univ 1))
include hx

theorem returnedTyped (hz : Judges Γ z (base x)) :
    Judges Γ (returned x z) (base x) :=
  (retractTyped hx).applyFn ((restrictTyped hx).applyFn hz)

theorem returnedAt (hz : Judges Γ z (base x)) :
    ∃ p, Judges Γ p (.two .ident (returned x z) z) := by
  have v := baseTyped hx
  have t : Judges Γ (.one .snd z) shape := hz.snd
  have k := (shapeTyped Γ).reverse t (projectTyped t) (retractionAt t)
  have q := (overTyped hx hz.fst).ap (projectTyped t) t k
  have e := pointTyped hx hz.fst t
  have r := q.conv (.ident v (returnedTyped hx hz) e)
    (.two (.trans (overBeta _ _ _) (returnedBeta _ _).symm) (overBeta _ _ _))
  exact ⟨_,v.concat (returnedTyped hx hz) e hz r
    (repackPathTyped hx (shapeTyped _) hz)⟩

theorem retraction :
    ∃ p, Judges Γ p (.two .ident (after (base x) (retract x) (restrict x))
      (Canonical.idFn (base x))) := by
  have k := baseTyped hx
  have a := k.after (retractTyped hx) (restrictTyped hx)
  have b := Canonical.idTyped k
  have z := Judges.here (Γ:=Γ) (a:=base x)
  rw [wkBase] at z
  obtain ⟨_,w⟩ := returnedAt (hx.wk _) z
  have e := w.conv (.ident (k.wk _) ((a.wkFn _).applyFn .here) ((b.wkFn _).applyFn .here))
  refine ⟨_,Ext.bodyTyped k (k.wk _) a b (.lam k (e (.two ?_ (.symm .beta))))⟩
  rw [wk_after]
  simp only [wk_subst,sub_restrict,sub_retract,sub_base]
  exact (afterBeta _ _ _ _).symm

variable (ha : Judges Γ a ((base x).fn (.univ 0)))
include ha

theorem recoveredAt (hz : Judges Γ z (base x)) :
    ∃ p, Judges Γ p (.two .ident (.two .app (back x (pull x a)) z) (.two .app a z)) := by
  obtain ⟨_,p⟩ := returnedAt hx hz
  have q := ha.ap (returnedTyped hx hz) hz p
  exact ⟨_,q.conv (.ident (.typeU 0) ((backTyped hx (pullTyped hx ha)).applyFn hz)
    (ha.applyFn hz)) (.two (backPullBeta _ _ _).symm (.refl _))⟩

theorem recovered : ∃ p, Judges Γ p (.two .ident (back x (pull x a)) a) := by
  have z := Judges.here (Γ:=Γ) (a:=base x)
  rw [wkBase] at z
  have f := ha.wkFn (base x)
  rw [wkBase] at f
  obtain ⟨p,w⟩ := recoveredAt (hx.wk _) f z
  refine ⟨_,Ext.bodyTyped (baseTyped hx) (Judges.typeU 0) (backTyped hx (pullTyped hx ha)) ha
    (.lam (baseTyped hx) (t:=p) ?_)⟩
  simpa only [wk_subst,sub_back,sub_pull,Env.bind] using w

end RSTT.FlatParameters.Derivation.Triangle39
