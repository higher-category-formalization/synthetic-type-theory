import FlatParameters.MixedExt
import FlatParameters.ApplyExt

/-! Open application for small-valued families over the next universe. -/
namespace RSTT.FlatParameters.Mixed
open TT Ext
variable {Γ : Env} {a b x p f g h : Expr} {i : Nat}

def atFamily (i : Nat) (a p : Expr) := evaluate (ext i) a p
def apply (i : Nat) (a p f g h : Expr) := Expr.two .app (evaluate (atFamily i a p) f g) h

theorem raw (Γ : Env) (i : Nat) :
    Judges Γ (ext i)
      (.bind .pi (.univ (i+1)) (onType i (.var 0))) :=
  extTyped Γ i

theorem atFamilyTyped (ha : Judges Γ a (.univ (i+1))) (hp : Judges Γ p (a.fn (.univ i))) :
    Judges Γ (atFamily i a p) (onFamily a p) := by
  have t := (raw Γ i).app ha
  rw [← sub_replace, sub_type] at t
  change Judges Γ _ (onType i a) at t
  have r := t.app hp
  rw [← sub_replace, sub_family, sub_replace, Expr.sub_wk] at r
  exact r

theorem applyTyped (ha : Judges Γ a (.univ (i+1))) (hp : Judges Γ p (a.fn (.univ i)))
    (hf : Judges Γ f (pi a p)) (hg : Judges Γ g (pi a p)) (hh : Judges Γ h (hom a f g)) :
    Judges Γ (apply i a p f g h) (.two .ident f g) := by
  have t := (atFamilyTyped ha hp).app hf
  rw [← sub_replace, sub_first, sub_replace, Expr.sub_wk, sub_replace, Expr.sub_wk] at t
  change Judges Γ _ (onFirst a p f) at t
  have r := t.app hg
  rw [← sub_replace, sub_fn, sub_hom, sub_replace, Expr.sub_wk, sub_replace, Expr.sub_wk] at r
  simp only [sub_replace, Expr.subst, Expr.sub_wk] at r
  exact r.applyFn hh


theorem bodyTyped (ha : Judges Γ a (.univ (i+1))) (hb : Judges (Γ.bind a) b (.univ i))
    (hf : Judges Γ f (.bind .pi a b)) (hg : Judges Γ g (.bind .pi a b))
    (hh : Judges Γ h (hom a f g)) :
    Judges Γ (apply i a (.bind .lam a b) f g h) (.two .ident f g) := by
  have k : Judges Γ (.bind .lam a b) (a.fn (.univ i)) := .lam ha hb
  have w := piTyped ha k
  exact applyTyped ha k (hf.conv w (.bind (.refl _) (familyBeta a b).symm))
    (hg.conv w (.bind (.refl _) (familyBeta a b).symm)) hh

end RSTT.FlatParameters.Mixed
