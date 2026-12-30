import FlatParameters.NamesCut
import FlatParameters.UnaryPower

/-! Use the same contractible extra coordinate as SmallPower.thick.
The projection has a section by reflexivity; only this retraction
is needed to return a classifier to the original base. -/
namespace RSTT.FlatParameters.Derivation.SmallNames
open TT Products Transpose LICS.Mode
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000
variable {Γ : Env} {n m : Nat} {x y f a p : Expr}

def point (x : Expr) := Expr.bind .sigma (.univ 0) (identAt x)
def root (x : Expr) := Expr.pack (point x) x (.one .refl x)
def thick (x : Expr) := pairOf x (point x)
def project (x : Expr) := Expr.bind .lam (thick x) (.one .fst (.var 0))
def insert (x : Expr) :=
  Expr.bind .lam x (.pack ((thick x).wk 0) (.var 0) ((root x).wk 0))
def up (x a : Expr) := after (thick x) a (project x)
def down (x a : Expr) := after x (up x a) (insert x)

theorem thick_variable : thick (.var 0) = (SmallPower.thick (Script.free 0) 1).raw := rfl

section
variable (hx : Judges Γ x (.univ 0))
include hx

theorem pointTyped : Judges Γ (point x) (.univ 1) :=
  .sigma (i:=1) (j:=1) (.typeU 0) (.ident (.typeU 0) (hx.wk _) .here)

theorem rootTyped : Judges Γ (root x) (point x) := by
  refine .pack (pointTyped hx) hx ?_
  rw [identAt,Expr.subst,Expr.sub_wk]
  exact .refl hx

theorem thickTyped : Judges Γ (thick x) (.univ 1) := pairTyped hx (pointTyped hx)

theorem projectTyped : Judges Γ (project x) ((thick x).fn x) :=
  .lam (thickTyped hx) (.fst (.here (a:=thick x)))

theorem insertTyped : Judges Γ (insert x) (x.fn (thick x)) := by
  rw [insert,Expr.fn,thick,wk_pairOf]
  exact .lam hx (Cocart.putTyped (hx.wk x) ((pointTyped hx).wk x) .here ((rootTyped hx).wk x))

theorem upTyped (ha : Judges Γ a (x.fn (.univ 0))) :
    Judges Γ (up x a) ((thick x).fn (.univ 0)) :=
  (thickTyped hx).after ha (projectTyped hx)

end

theorem downBeta (x a : Expr) :
    Conv (down x a) (.bind .lam x (.two .app (a.wk 0) (.var 0))) := by
  refine (afterAssoc x (thick x) a (project x) (insert x)).trans ?_
  refine .bind (.refl _) (.two (.refl _) ?_)
  rw [wk_after]
  refine (afterBeta _ _ _ _).trans ?_
  exact .trans .beta (.trans (.one .beta) .fst)

theorem downTyped (hx : Judges Γ x (.univ 0)) (ha : Judges Γ a (x.fn (.univ 0))) :
    Judges Γ (down x a) (x.fn (.univ 0)) :=
  hx.after (upTyped hx ha) (insertTyped hx)

theorem retract (hx : Judges Γ x (.univ 0)) (ha : Judges Γ a (x.fn (.univ 0))) :
    Judges Γ (.one .eta a) (.two .ident (down x a) a) :=
  (Judges.piEta ha).conv (.ident (hx.fn (.typeU 0)) (downTyped hx ha) ha)
    (.two (downBeta _ _).symm (.refl _))

end RSTT.FlatParameters.Derivation.SmallNames
