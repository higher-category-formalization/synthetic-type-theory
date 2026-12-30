import FlatParameters.SingletonEvaluationAction

/-! The two homotopies and the resulting ordinary equivalence. No local edge hypothesis is used for evaluation. -/
namespace RSTT.FlatParameters.Derivation.SingletonMap
open TT
open Diagram38.Interval (X center walk xTyped centerTyped walkAt)
open RelativeGluing (Map sub_Map mapping)
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
set_option pp.maxSteps 1500

variable {Γ : Env} {a b h g z p : Expr}
def compare (a b h : Expr) :=
  Expr.bind .lam X (sectionPath (a.wk 0) (b.wk 0) (h.wk 0) (.var 0) (.two .app walk (.var 0)))
def extPath (a b h : Expr) :=
  Mixed.apply 0 X (.bind .lam X (family a b))
    (twice (extend a b) (ev a b) h) h (compare a b h)
def evLeft (a b : Expr) := Expr.bind .lam (Map X a b) (extPath (a.wk 0) (b.wk 0) (.var 0))
def evRight (a b : Expr) := Expr.bind .lam (functions a b) (.one .refl (.var 0))

theorem evExtension (a b g : Expr) : Conv (twice (ev a b) (extend a b) g) g :=
  .trans (evBeta _ _ _) (.trans (.two (extendBeta _ _ _) (.refl _))
    (.trans (spreadBeta _ _ _ _) (.trans (.two (.refl _) centerRefl) .ind)))
theorem extensionEvAt (a b h z : Expr) :
    Conv (.two .app (twice (extend a b) (ev a b) h) z)
      (move a b (.two .app h center) z (.two .app walk z)) :=
  .trans (.two (.two (.refl _) (evBeta _ _ _)) (.refl _))
    (.trans (.two (extendBeta _ _ _) (.refl _)) (spreadBeta _ _ _ _))

theorem wkEv (a b : Expr) : (ev a b).wk 0 = ev (a.wk 0) (b.wk 0) := by
  simp only [wk_subst,sub_ev]
theorem wkExtend (a b : Expr) : (extend a b).wk 0 = extend (a.wk 0) (b.wk 0) := by
  simp only [wk_subst,sub_extend]
theorem wkFunctions (a b : Expr) :
    (functions a b).wk 0 = functions (a.wk 0) (b.wk 0) := by
  simp only [wk_subst,sub_functions]

variable (ha : Judges Γ a (X.fn (.univ 0))) (hb : Judges Γ b (X.fn (.univ 0)))
include ha hb

theorem compareTyped (hh : Judges Γ h (Map X a b)) :
    Judges Γ (compare a b h) (Ext.hom X (twice (extend a b) (ev a b) h) h) := by
  have k : Judges (Γ.bind X) (.var 0) X := .here
  have v := (extendTyped ha hb).applyFn ((evTyped ha hb).applyFn hh)
  have q := mapping (weaken v X) k
  have u := mapping (weaken hh X) k
  have p := sectionPathTyped (ha.wkFn X) (hb.wkFn X) (weaken hh X) k (walkAt k)
  refine .lam (xTyped Γ) (p.conv (.ident (familyTyped ha hb) q u) (.two ?_ (.refl _)))
  simp only [Expr.wk,wkEv,wkExtend,twice]
  exact (extensionEvAt _ _ _ _).symm
theorem extPathTyped (hh : Judges Γ h (Map X a b)) :
    Judges Γ (extPath a b h) (roundTrip (extend a b) (ev a b) h) :=
  Mixed.bodyTyped (xTyped Γ) (familyTyped ha hb)
    ((extendTyped ha hb).applyFn ((evTyped ha hb).applyFn hh)) hh (compareTyped ha hb hh)
theorem evLeftTyped : Judges Γ (evLeft a b) (homotopyId (Map X a b) (extend a b) (ev a b)) := by
  have h := Judges.here (Γ:=Γ) (a:=Map X a b)
  rw [wkMap] at h
  rw [homotopyId,wkExtend,wkEv]
  exact .lam (mapSort ha hb) (extPathTyped (ha.wkFn _) (hb.wkFn _) h)
theorem evRightTyped :
    Judges Γ (evRight a b) (homotopyId (functions a b) (ev a b) (extend a b)) := by
  have h := Judges.here (Γ:=Γ) (a:=functions a b)
  rw [wkFunctions] at h
  rw [homotopyId,wkEv,wkExtend]
  have d := roundTripTyped (functionsTyped (ha.wkFn _) (hb.wkFn _))
    (evTyped (ha.wkFn _) (hb.wkFn _)) (extendTyped (ha.wkFn _) (hb.wkFn _)) h
  exact .lam (functionsTyped ha hb) ((Judges.refl h).conv d
    (.two (evExtension _ _ _).symm (.refl _)))

def evWitness (a b : Expr) :=
  QuasiInverse.isEquiv 1 0 (Map X a b) (functions a b) (ev a b) (extend a b)
    (evLeft a b) (evRight a b)
theorem evEquiv : Judges Γ (evWitness a b)
    (invertible (Map X a b) (functions a b) (ev a b)) :=
  QuasiInverse.isEquivTyped (mapSort ha hb) (functionsTyped ha hb) (evTyped ha hb)
    (extendTyped ha hb) (evLeftTyped ha hb) (evRightTyped ha hb)

end RSTT.FlatParameters.Derivation.SingletonMap
