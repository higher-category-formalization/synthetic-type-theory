import FlatParameters.Naturality

/-! A square of flat maps with a pointwise path lifts to a square
on modal types, at every ordinary input. Axiom 3 is used backwards
in the flat branch of elimination. -/
namespace RSTT.FlatParameters
open TT LICS.Mode
variable {Γ : Env} {a b c d g f v h p z : Expr} {i j k l : Nat}

def twice (g f z : Expr) := Expr.two .app g (.two .app f z)
def twiceFlat (g f z : Expr) := twice (.one .mapFlat g) (.one .mapFlat f) z
def square (g f v h z : Expr) := Expr.two .ident (twiceFlat g f z) (twiceFlat v h z)

def squareMotive (g f v h : Expr) :=
  square (g.wk 0) (f.wk 0) (v.wk 0) (h.wk 0) (.var 0)
def atTop (g f : Expr) := twice (g.wk 0) (f.wk 0) (.var 0)

def liftSquare (g f v h p z : Expr) := Expr.bind .letFlat z
  (inverseTerm (.two .flatId (atTop g f) (atTop v h)) (.one .introFlat p))

theorem squareMotive_inst (g f v h z : Expr) :
    Expr.subst 0 z (squareMotive g f v h) = square g f v h z := by
  simp only [squareMotive, square, twiceFlat, twice, Expr.subst, Expr.sub_wk]
  rfl

theorem squareMotive_branch (g f v h : Expr) : branch (squareMotive g f v h) =
    square (g.wk 0) (f.wk 0) (v.wk 0) (h.wk 0) (.one .introFlat (.var 0)) := by
  have k (x : Expr) : sub boxTop (x.wk 0) = x.wk 0 := branch_wk x
  simp only [branch, squareMotive, square, twiceFlat, twice, sub, k]; rfl

theorem twiceFlatBeta (g f z : Expr) :
    Conv (twiceFlat g f (.one .introFlat z)) (.one .introFlat (twice g f z)) :=
  .trans (.two (.refl _) .mapFlat) .mapFlat

theorem squareTyped (hd : Judges (Γ.lock .flat) d (.univ l))
    (hg : Judges (Γ.lock .flat) g (b.fn d)) (hf : Judges (Γ.lock .flat) f (a.fn b))
    (hv : Judges (Γ.lock .flat) v (c.fn d)) (hh : Judges (Γ.lock .flat) h (a.fn c))
    (hz : Judges Γ z (.one .flat a)) :
    Judges Γ (square g f v h z) (.univ l) :=
  .ident (.flat hd) ((Judges.mapFlat hg).applyFn ((Judges.mapFlat hf).applyFn hz))
    ((Judges.mapFlat hv).applyFn ((Judges.mapFlat hh).applyFn hz))

theorem Judges.lockFn (hf : Judges (Γ.lock .flat) f (a.fn b)) (t : Expr) (μ : Mode := plain) :
    Judges ((Γ.snoc μ t).lock .flat) (f.wk 0) ((a.wk 0).fn (b.wk 0)) := by
  rw [← wk_fn]; exact hf.wkLock t μ

theorem liftSquareTyped (ha : Judges (Γ.lock .flat) a (.univ i))
    (hd : Judges (Γ.lock .flat) d (.univ l))
    (hg : Judges (Γ.lock .flat) g (b.fn d)) (hf : Judges (Γ.lock .flat) f (a.fn b))
    (hv : Judges (Γ.lock .flat) v (c.fn d)) (hh : Judges (Γ.lock .flat) h (a.fn c))
    (hp : Judges ((Γ.snoc flat a).lock .flat) p (.two .ident (atTop g f) (atTop v h)))
    (hz : Judges Γ z (.one .flat a)) :
    Judges Γ (liftSquare g f v h p z) (square g f v h z) := by
  let w := Expr.one .flat a
  have m := squareTyped (hd.wkLock w) (hg.lockFn w) (hf.lockFn w)
    (hv.lockFn w) (hh.lockFn w) (Judges.here (a:=w))
  have k : Judges ((Γ.snoc flat a).lock .flat) (.var 0) (a.wk 0) := Judges.top (bottom _)
  have e := (hg.lockFn a flat).applyFn ((hf.lockFn a flat).applyFn k)
  have e' := (hv.lockFn a flat).applyFn ((hh.lockFn a flat).applyFn k)
  have s := squareTyped (hd.wkLock a flat) (hg.lockFn a flat) (hf.lockFn a flat)
    (hv.lockFn a flat) (hh.lockFn a flat) (.introFlat k)
  have q := boxPath (hd.wkLock a flat) e e' hp
  rw [← squareMotive_inst]
  refine Judges.letFlat (ν:=plain) (LICS.Mode.refl _) ha m ?_ hz
  rw [squareMotive_branch]
  exact q.conv s (.two (twiceFlatBeta _ _ _).symm (twiceFlatBeta _ _ _).symm)

end RSTT.FlatParameters
