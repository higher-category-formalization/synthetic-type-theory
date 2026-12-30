import FlatParameters.Funext
import FlatParameters.FiberComparison.Equivalences

/-! Application of derived function extensionality to open sections.
The domain and the family use a common universe level. -/
namespace RSTT.FlatParameters.Ext
open TT
variable {Γ : Env} {a b x p f g h : Expr} {i j : Nat}

def pi (a p : Expr) := Expr.bind .pi a (.two .app (p.wk 0) (.var 0))
def hom (a f g : Expr) := Expr.bind .pi a (.two .ident
  (.two .app (f.wk 0) (.var 0)) (.two .app (g.wk 0) (.var 0)))

def onFirst (a p f : Expr) := Expr.bind .pi (pi a p)
  ((hom (a.wk 0) (f.wk 0) (.var 0)).fn (.two .ident (f.wk 0) (.var 0)))

def onFamily (a p : Expr) := Expr.bind .pi (pi a p) (onFirst (a.wk 0) (p.wk 0) (.var 0))
def onType (i : Nat) (a : Expr) :=
  Expr.bind .pi (a.fn (.univ i)) (onFamily (a.wk 0) (.var 0))

def atFamily (i : Nat) (a p : Expr) :=
  evaluate (Derivation.shift i Derivation.extProof.read) a p

def apply (i : Nat) (a p f g h : Expr) :=
  Expr.two .app (evaluate (atFamily i a p) f g) h

theorem sub_pi (s : Sub) (a p : Expr) : sub s (pi a p) = pi (sub s a) (sub s p) := by
  simp only [pi, sub, sub_wk]; rfl

theorem sub_hom (s : Sub) (a f g : Expr) :
    sub s (hom a f g) = hom (sub s a) (sub s f) (sub s g) := by
  simp only [hom, sub, sub_wk]; rfl

theorem sub_first (s : Sub) (a p f : Expr) :
    sub s (onFirst a p f) = onFirst (sub s a) (sub s p) (sub s f) := by
  simp only [onFirst, sub, sub_pi, sub_fn, sub_hom, sub_wk]; rfl

theorem sub_family (s : Sub) (a p : Expr) :
    sub s (onFamily a p) = onFamily (sub s a) (sub s p) := by
  simp only [onFamily, sub, sub_pi, sub_first, sub_wk]; rfl

theorem sub_type (s : Sub) (i : Nat) (a : Expr) :
    sub s (onType i a) = onType i (sub s a) := by
  simp only [onType, sub, sub_fn, sub_family, sub_wk]; rfl

theorem raw (Γ : Env) (i : Nat) :
    Judges Γ (Derivation.shift i Derivation.extProof.read)
      (.bind .pi (.univ i) (onType i (.var 0))) :=
  Derivation.functionExtensionality Γ i

theorem atFamilyTyped (ha : Judges Γ a (.univ i)) (hp : Judges Γ p (a.fn (.univ i))) :
    Judges Γ (atFamily i a p) (onFamily a p) := by
  have t := (raw Γ i).app ha
  rw [← sub_replace, sub_type] at t
  change Judges Γ _ (onType i a) at t
  have r := t.app hp
  rw [← sub_replace, sub_family, sub_replace, Expr.sub_wk] at r
  exact r

theorem applyTyped (ha : Judges Γ a (.univ i)) (hp : Judges Γ p (a.fn (.univ i)))
    (hf : Judges Γ f (pi a p)) (hg : Judges Γ g (pi a p)) (hh : Judges Γ h (hom a f g)) :
    Judges Γ (apply i a p f g h) (.two .ident f g) := by
  have t := (atFamilyTyped ha hp).app hf
  rw [← sub_replace, sub_first, sub_replace, Expr.sub_wk, sub_replace, Expr.sub_wk] at t
  change Judges Γ _ (onFirst a p f) at t
  have r := t.app hg
  rw [← sub_replace, sub_fn, sub_hom, sub_replace, Expr.sub_wk, sub_replace, Expr.sub_wk] at r
  simp only [sub_replace, Expr.subst, Expr.sub_wk] at r
  exact r.applyFn hh

theorem familyBeta (a b : Expr) :
    Conv (.two .app ((Expr.bind .lam a b).wk 0) (.var 0)) b := by
  rw [Expr.wk]
  apply Conv.trans .beta
  have k : insertAt 1 = up Nat.succ := by funext i; cases i <;> simp [insertAt,up]
  have t : replaceAt 0 (.var 0) ∘ up Nat.succ = Expr.var := by
    funext i; cases i <;> simp [Function.comp_apply, up, replaceAt]
  rw [← rename_insert, k, ← sub_replace, ren_sub, t, sub_id]
  exact .refl _

theorem piTyped (ha : Judges Γ a (.univ i)) (hp : Judges Γ p (a.fn (.univ j))) :
    Judges Γ (pi a p) (.univ (max i j)) :=
  .pi ha ((hp.wkFn a).applyFn .here)

theorem bodyTyped (ha : Judges Γ a (.univ i)) (hb : Judges (Γ.bind a) b (.univ i))
    (hf : Judges Γ f (.bind .pi a b)) (hg : Judges Γ g (.bind .pi a b))
    (hh : Judges Γ h (hom a f g)) :
    Judges Γ (apply i a (.bind .lam a b) f g h) (.two .ident f g) := by
  have k : Judges Γ (.bind .lam a b) (a.fn (.univ i)) := .lam ha hb
  have w := piTyped ha k
  exact applyTyped ha k (hf.conv w (.bind (.refl _) (familyBeta a b).symm))
    (hg.conv w (.bind (.refl _) (familyBeta a b).symm)) hh

end RSTT.FlatParameters.Ext
