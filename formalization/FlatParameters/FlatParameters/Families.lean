import FlatParameters.DecodeSpaces
import FlatParameters.FlatDescent
import FlatParameters.AtProjection

/-! A covariant family consists of the family and a witness over every
interval in the base. No smallness of this sigma type is assumed. -/
namespace RSTT.FlatParameters.Space
open TT LICS.Mode
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
variable {Γ : Env} {x h : Expr}

def base (x : Expr) := x.fn universe₀
def maps (x : Expr) := x.fn codes
def forget (x : Expr) := post x codes decode
def property (x : Expr) := Expr.bind .lam (base x) (covariant (x.wk 0) (.var 0))
def families (x : Expr) := Display.total (base x) (property x)
def underlying (x : Expr) := Display.fst (base x) (property x)
def instances (x h : Expr) := Display.over (base x) (property x) h

theorem sub_covariant (s : Sub) (x h : Expr) :
    sub s (covariant x h) = covariant (sub s x) (sub s h) := by
  have et : sub s test = test := by rfl
  simp only [covariant,Display.powered,Expr.power,sub_fn,sub,sub_after,sub_wk,et]; rfl

theorem sub_property (s : Sub) (x : Expr) : sub s (property x) = property (sub s x) := by
  simp only [property, base, universe₀, sub, sub_fn, sub_covariant, sub_wk]; rfl

theorem wk_property (x : Expr) : (property x).wk 0 = property (x.wk 0) := by
  rw [wk_subst,wk_subst,sub_property]

theorem propertyBeta (x h : Expr) :
    Conv (.two .app (property x) h) (covariant x h) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_covariant,sub_replace,Expr.sub_wk]
  exact .refl _

theorem baseTyped (hx : Judges Γ x (.univ 1)) : Judges Γ (base x) (.univ 1) :=
  hx.fn (.typeU _)

theorem mapsTyped (hx : Judges Γ x (.univ 1)) : Judges Γ (maps x) (.univ 1) :=
  hx.fn (universeTyped _)

theorem forgetTyped (hx : Judges Γ x (.univ 1)) :
    Judges Γ (forget x) ((maps x).fn (base x)) := hx.post (universeTyped _) (decodeTyped _)

theorem propertyTyped (hx : Judges Γ x (.univ 1)) :
    Judges Γ (property x) ((base x).fn (.univ 1)) := by
  apply Judges.lam (baseTyped hx)
  have h := Judges.here (Γ:=Γ) (a:=base x)
  rw [base,wk_fn] at h
  exact covariantTyped (hx.wk _) h

theorem familiesTyped (hx : Judges Γ x (.univ 1)) :
    Judges Γ (families x) (.univ 1) := Display.totalTyped (baseTyped hx) (propertyTyped hx)

theorem underlyingTyped (hx : Judges Γ x (.univ 1)) :
    Judges Γ (underlying x) ((families x).fn (base x)) :=
  Display.fstTyped (baseTyped hx) (propertyTyped hx)

theorem instancesTyped (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (base x)) :
    Judges Γ (instances x h) (.univ 1) := Display.overTyped (baseTyped hx) (propertyTyped hx) hh

def recover (x h : Expr) := Display.pointComparison 1 1 (base x) (property x) h

theorem recoverTyped (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (base x)) :
    Judges Γ (recover x h) (equivType (covariant x h) (instances x h)) :=
  (Display.pointComparisonTyped (baseTyped hx) (propertyTyped hx) hh).conv
    (equivTyped (covariantTyped hx hh) (instancesTyped hx hh))
    (equivCongr (propertyBeta x h) (.refl _))

end RSTT.FlatParameters.Space
