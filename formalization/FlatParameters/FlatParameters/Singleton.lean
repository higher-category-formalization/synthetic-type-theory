import FlatParameters.Action
import FlatParameters.Based

/-! Contract the fibers of the actual identity, by based induction
with a moving endpoint. -/
namespace RSTT.FlatParameters
open TT
namespace Canonical
variable {Γ : Env} {a b x y z p : Expr} {i j : Nat}
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

def idFn (a : Expr) := Expr.bind .lam a (.var 0)
def sing (a y : Expr) := fiber a (idFn a) y
def element (a y x p : Expr) := Expr.pack (sing a y) x p
def center (a y : Expr) := element a y y (.one .refl y)
def aim (a x y p : Expr) := Expr.two .ident (center a y) (element a y x p)

theorem idTyped (ha : Judges Γ a (.univ i)) :
    Judges Γ (idFn a) (a.fn a) := .lam ha .here

theorem singTyped (ha : Judges Γ a (.univ i)) (hy : Judges Γ y a) :
    Judges Γ (sing a y) (.univ i) := by
  have f := fiberTyped ha ha (idTyped ha) hy
  rw [Nat.max_self] at f
  exact f

theorem elementTyped (ha : Judges Γ a (.univ i))
    (hy : Judges Γ y a) (hx : Judges Γ x a) (hp : Judges Γ p (.two .ident x y)) :
    Judges Γ (element a y x p) (sing a y) := by
  refine Judges.pack (singTyped ha hy) hx ?_
  rw [Expr.subst,Expr.subst,Expr.sub_wk,Expr.sub_wk]
  exact hp.conv (Judges.ident ha ((idTyped ha).applyFn hx) hy) (.two (.symm .beta) (.refl _))

theorem aimTyped (ha : Judges Γ a (.univ i)) (hx : Judges Γ x a)
    (hy : Judges Γ y a) (hp : Judges Γ p (.two .ident x y)) :
    Judges Γ (aim a x y p) (.univ i) :=
  .ident (singTyped ha hy) (elementTyped ha hy hy (.refl hy)) (elementTyped ha hy hx hp)

def goalAt (a x : Expr) :=
  Expr.bind .lam a (.bind .lam (identAt x)
    (aim ((a.wk 0).wk 0) ((x.wk 0).wk 0) (.var 1) (.var 0)))

theorem goalTyped (ha : Judges Γ a (.univ i)) (hx : Judges Γ x a) :
    Judges Γ (goalAt a x) (motive i a x) := by
  have u := Judges.ident (ha.wk a) (hx.wk a) Judges.here
  exact .lam ha (.lam u (aimTyped ((ha.wk a).wk (identAt x))
    ((hx.wk a).wk (identAt x)) ((Judges.here (Γ:=Γ) (a:=a)).wk (identAt x)) .here))

theorem sub_aim (s : Sub) (a x y p : Expr) :
    sub s (aim a x y p) = aim (sub s a) (sub s x) (sub s y) (sub s p) := by
  simp only [aim,center,element,sing,sub,sub_fiber,idFn]; rfl

theorem computes (a x y p : Expr) :
    Conv (evaluate (goalAt a x) y p) (aim a x y p) := by
  apply Conv.trans (.two .beta (.refl _))
  rw [← sub_replace,sub,sub_aim,sub_wk,sub_wk,sub_replace (a.wk 0),sub_replace (x.wk 0),Expr.sub_wk,Expr.sub_wk]
  apply Conv.trans .beta
  rw [← sub_replace,sub_aim,sub_replace (a.wk 0),sub_replace (x.wk 0),Expr.sub_wk,Expr.sub_wk]
  change Conv (aim a x (sub _ (y.wk 0)) p) _
  rw [sub_replace,Expr.sub_wk]
  exact .refl _

def walk (i : Nat) (a x y p : Expr) :=
  evaluate (evaluate (.two (.ind i) a x) (goalAt a x) (.one .refl (center a x))) y p

theorem walkTyped (ha : Judges Γ a (.univ i)) (hx : Judges Γ x a)
    (hy : Judges Γ y a) (hp : Judges Γ p (.two .ident x y)) :
    Judges Γ (walk i a x y p) (aim a x y p) := by
  have m := goalTyped ha hx
  have t : Judges Γ (evaluate (goalAt a x) x (.one .refl x)) (.univ i) := by
    have k := m.app hx
    rw [← sub_replace, sub_fn, sub_replace, identAt, Expr.subst, Expr.sub_wk] at k
    exact k.applyFn (.refl hx)
  have c : Judges Γ (center a x) (sing a x) := elementTyped ha hx hx (.refl hx)
  have d := (Judges.refl c).conv t (computes a x x (.one .refl x)).symm
  exact (Judges.j ha hx m d hy hp).conv (aimTyped ha hx hy hp) (computes _ _ _ _)

def atFiber (a y : Expr) := Expr.bind .lam (sing a y)
  (.two .ident ((center a y).wk 0) (.var 0))

theorem atTyped (ha : Judges Γ a (.univ i)) (hy : Judges Γ y a) :
    Judges Γ (atFiber a y) ((sing a y).fn (.univ i)) := by
  have c : Judges Γ (center a y) (sing a y) := elementTyped ha hy hy (.refl hy)
  have s := singTyped ha hy
  exact .lam s (.ident (s.wk _) (c.wk _) .here)

theorem atCompute (a y z : Expr) :
    Conv (.two .app (atFiber a y) z) (.two .ident (center a y) z) := by
  refine Conv.trans .beta ?_
  rw [Expr.subst,Expr.sub_wk]
  exact .refl _

end Canonical
end RSTT.FlatParameters
