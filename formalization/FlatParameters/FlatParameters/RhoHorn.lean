import FlatParameters.RhoReplace

/-! A horn consists of the two edges sharing their source, with a specified path there. Sections use transport over this path. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Pullback

def startAt (i b x : Form) := lam (arr i x) fun f => app f b
def horn (i b x : Form) := edges (arr i x) (arr i x) (startAt i b x) (startAt i b x)
def sectionsAt (i a f : Form) := all i fun j => app a (app f j)
def moveAt (i b x a f g p : Form) := lam (sectionsAt i a f) fun s =>
  TT.Induction.carry 0 x a (app f b) (app s b) (app g b) p
def finalAt (i b a g : Form) := lam (sectionsAt i a g) fun t => app t b
def displayed (i b x a f g p : Form) :=
  edges (sectionsAt i a f) (sectionsAt i a g) (moveAt i b x a f g p) (finalAt i b a g)
def family (i b x a : Form) := lam (horn i b x) fun w =>
  displayed i b x a (fst w) (fst (snd w)) (snd (snd w))
def baseData (n : Nat) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form) :=
  bind (U 0) fun i => bind i fun b => bind (U n) (body i b)
def withFamily (n : Nat) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form) :=
  baseData n bind fun i b x => bind (arr x (U 0)) (body i b x)
def baseTerm (n : Nat) := baseData n lam horn
def baseSpec (n : Nat) := baseData n all fun _ _ _ => U n
def familyTerm (n : Nat) := withFamily n lam family
def familySpec (n : Nat) := withFamily n all fun i b x _ => arr (horn i b x) (U 0)
theorem hornChecked0 : Every .empty (baseTerm 0 0) (baseSpec 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem hornChecked1 : Every .empty (baseTerm 1 0) (baseSpec 1 0) :=
  validate (by unfold accepts; decide +kernel)
theorem familyChecked0 : Every .empty (familyTerm 0 0) (familySpec 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem familyChecked1 : Every .empty (familyTerm 1 0) (familySpec 1 0) :=
  validate (by unfold accepts; decide +kernel)
end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
