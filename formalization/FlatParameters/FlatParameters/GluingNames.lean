import FlatParameters.TypeSlice
import FlatParameters.FourConditions

/-! The precise input of the four tests on the family of LICS §6.1. -/

namespace RSTT.FlatParameters.Directed
open TT LICS.Mode
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

def product (c : Expr) := Expr.bind .sigma (c.fn TT.cat) I
def familyOn (c : Expr) :=
  Expr.bind .lam (product c) (family (c.wk 0) (.one .fst (.var 0)) (.one .snd (.var 0)))
def pointAt (c d i : Expr) := Expr.pack (product c) d i

variable {Γ : Env} {c d i h : Expr}
theorem productTyped (hc : Judges Γ c (.univ 0)) : Judges Γ (product c) (.univ 1) :=
  .sigma (i:=1) (j:=0) (hc.fn (Categories.categoryTyped Γ)) (.basic .interval)

theorem pointAtTyped (hc : Judges Γ c (.univ 0)) (hd : Judges Γ d (c.fn TT.cat))
    (hi : Judges Γ i I) : Judges Γ (pointAt c d i) (product c) :=
  .pack (productTyped hc) hd hi

theorem familyOnTyped (hc : Judges Γ c (.univ 0)) :
    Judges Γ (familyOn c) ((product c).fn (.univ 0)) := by
  have z := Judges.here (Γ:=Γ) (a:=product c)
  change Judges _ _ (.bind .sigma ((c.fn TT.cat).wk 0) I) at z
  rw [wk_fn,Expr.constant_wk TT.cat_typed.scope] at z
  exact .lam (productTyped hc) (familyTyped (hc.wk _) (.fst z) (.snd z))

def tests (c : Expr) := Categories.four (product c) (familyOn c)
def names (c : Expr) := Categories.names (product c) (familyOn c)
def compare (c : Expr) := Categories.classify (product c) (familyOn c)
def name (c h : Expr) := Expr.one .out (inverseTerm (.one .snd (compare c)) h)

theorem compareTyped (hc : Judges (Γ.lock flat) c (.univ 0)) :
    Judges Γ (compare c) (equivType (.one .flat (names c)) (.one .flat (tests c))) :=
  Categories.classifyTyped (productTyped hc) (familyOnTyped hc)

theorem nameTyped (hc : Judges (Γ.lock flat) c (.univ 0))
    (hh : Judges Γ h (.one .flat (tests c))) : Judges Γ (name c h) (names c) :=
  .out (inverseAt (equivProof (compareTyped hc)) hh)

end RSTT.FlatParameters.Directed
