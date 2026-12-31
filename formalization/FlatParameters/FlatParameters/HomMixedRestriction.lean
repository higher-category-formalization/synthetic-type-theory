import FlatParameters.HomPathInduction

/-! A path given on the domain of a restriction equivalence extends
to a pointwise path with the specified boundary. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
open Relative (faces res extension predicate)
namespace Induct

def params (n : Nat) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind (U 0) fun b => bind (arr a b) fun j => bind (U n) fun t =>
  bind (TT.restrictAt a b j t) (body a b j t)

def typeAt (n : Nat) (result : Form → Form → Form → Form → Form → Form → Form → Form) :=
  params n all fun a b j t _ => all (arr b t) fun f => all (arr b t) fun g =>
  all (faces a b j t f g) (result a b j t f g)

def restriction (n : Nat) := typeAt n fun a b j _ f g => extension a b j f g
def raw := typeAt 1 fun a b j t f g => three (predicate a b j t) f g
def base := params 1 lam fun a b j t _ =>
  lam (arr b t) fun u =>
    pair (extension a b j u u (Relative.pointed a (app (res a b j t) u)))
      (Relative.pointed b u) (lam a fun i => refl (refl (app u (app j i))))
def baseRaw := params 1 all fun a b j t _ => all (arr b t) fun u =>
  extension a b j u u (Relative.pointed a (app (res a b j t) u))
def baseType := params 1 all fun a b j t _ => Relative.baseCase a b j t (predicate a b j t)
theorem baseRawChecked : Every .empty (base 0) (baseRaw 0) :=
  validate (by unfold accepts; decide +kernel)
theorem baseSort : Every .empty (baseType 0) (.univ 2) :=
  validate (by unfold accepts; decide +kernel)
theorem baseBeta : Conv (baseType 0) (baseRaw 0) := by
  iterate 6 apply Conv.bind (.refl _)
  apply Conv.trans (.two (.two .beta (.refl _)) (.refl _))
  apply Conv.trans (.two .beta (.refl _))
  exact .beta

def body := lam (homType 1) fun h => lam baseType fun v =>
  params 1 lam fun a b j t e =>
    app (six h a t (arr b t) (res a b j t) e (predicate a b j t)) (five v a b j t e)
def inputs := arr (homType 1) (arr baseType raw)
theorem checked : Every .empty (body 0) (inputs 0) :=
  validate (by unfold accepts; decide +kernel)
theorem restrictionSort : Every .empty (restriction 1 0) (.univ 2) :=
  validate (by unfold accepts; decide +kernel)
theorem restrictionBeta : Conv (raw 0) (restriction 1 0) := by
  iterate 8 apply Conv.bind (.refl _)
  apply Conv.trans (.two (.two .beta (.refl _)) (.refl _))
  apply Conv.trans (.two .beta (.refl _))
  exact .beta

def restrictOp (n : Nat) := if n = 0 then Relative.restrictOp else evaluate (body 0) (homOp 1) (base 0)
theorem restrictTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges Γ (restrictOp n) (restriction n 0) := by
  rcases hn with rfl | rfl
  · exact Relative.restrictReady.closed 0 Γ
  · have h : Judges Γ (body 0) (inputs 0) := checked.closed 0 Γ
    have b := (baseRawChecked.conv baseSort baseBeta.symm).closed 0 Γ
    exact ((h.app (homTyped Γ 1 (by decide))).app b).conv (restrictionSort.closed 0 Γ) restrictionBeta

end Induct
end RSTT.FlatParameters.Derivation.HomLocality
