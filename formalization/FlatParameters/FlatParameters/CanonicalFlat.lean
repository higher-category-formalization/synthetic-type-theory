import FlatParameters.CanonicalNames
import FlatParameters.Embeddings

/-! A strictly commuting triangle remains commutative on the flat
types by dependent flat elimination. -/
namespace RSTT.FlatParameters.Specified
open TT LICS.Mode
variable {Γ : Env} {a b c f g k : Expr} {i : Nat}

def triangle (f g k z : Expr) := Expr.two .ident
  (twiceFlat g k z) (.two .app (.one .mapFlat f) z)
def triangleTerm (a f : Expr) := FlatPi.lam a
  (.one .refl (.one .introFlat (.two .app (f.wk 0) (.var 0))))

theorem triangleTyped (ha : Judges (Γ.lock flat) a (.univ i))
    (hc : Judges (Γ.lock flat) c (.univ i)) (hf : Judges (Γ.lock flat) f (a.fn c))
    (hg : Judges (Γ.lock flat) g (b.fn c)) (hk : Judges (Γ.lock flat) k (a.fn b))
    (he : Conv (twice (g.wk 0) (k.wk 0) (.var 0)) (.two .app (f.wk 0) (.var 0))) :
    Judges Γ (triangleTerm a f)
      (commutes (.one .flat a) (.one .mapFlat f) (.one .mapFlat g) (.one .mapFlat k)) := by
  apply Descent.onPoints (b:=triangle (f.wk 0) (g.wk 0) (k.wk 0) (.var 0)) (j:=i) ha
  · let w := Expr.one .flat a
    exact Judges.ident (.flat (hc.wkLock w))
      ((Judges.mapFlat (hg.lockFn w)).applyFn ((Judges.mapFlat (hk.lockFn w)).applyFn .here))
      ((Judges.mapFlat (hf.lockFn w)).applyFn .here)
  · have d (w : Expr) : sub boxTop (w.wk 0) = w.wk 0 := branch_wk w
    simp only [branch,triangle,twiceFlat,twice,sub,d]
    have z : Judges ((Γ.snoc flat a).lock flat) (.var 0) (a.wk 0) :=
      Judges.top (bottom _)
    have r := (hf.lockFn a flat).applyFn z
    have v := Judges.introFlat z
    have e := Judges.ident (.flat (hc.wkLock a flat))
      ((Judges.mapFlat (hg.lockFn a flat)).applyFn ((Judges.mapFlat (hk.lockFn a flat)).applyFn v))
      ((Judges.mapFlat (hf.lockFn a flat)).applyFn v)
    exact (Judges.refl (Judges.introFlat r)).conv e
      (.two (.symm (.trans (twiceFlatBeta _ _ _) (.one he))) (.symm .mapFlat))

end RSTT.FlatParameters.Specified
