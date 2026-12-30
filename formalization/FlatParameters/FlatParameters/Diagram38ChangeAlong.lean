import FlatParameters.Diagram38ChangeFamily

/-! Transport the pair along the inverse of each endpoint path. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Change
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open RelativeGluing (Map sub_Map)
variable {Γ : Env} {x a b c d h p q r : Expr}

def first (x b r : Expr) := same (x.wk 0) (.var 0) (b.wk 0) (r.wk 0)
def second (x c r : Expr) := same (x.wk 0) (c.wk 0) (.var 0) (r.wk 0)
def along (t a c m z p : Expr) := FlatParameters.transport 1 t a m z c (FlatParameters.reverse 1 t c a p)
def result (x a b c d h p q : Expr) :=
  let t := x.fn (.univ 0)
  let r := R x a b h
  let u := along t a c (first x b r) (seed x a b h) p
  along t b d (second x c r) u q

theorem instFirst (x b r a : Expr) :
    Expr.subst 0 a (first x b r) = same x a b r := by
  rw [first,← sub_replace,sub_same]
  simp only [sub_replace, Expr.sub_wk]; rfl
theorem instSecond (x c r b : Expr) :
    Expr.subst 0 b (second x c r) = same x c b r := by
  rw [second,← sub_replace,sub_same]
  simp only [sub_replace, Expr.sub_wk]; rfl
theorem alongTyped {t m z : Expr} (ht : Judges Γ t (.univ 1))
    (ha : Judges Γ a t) (hc : Judges Γ c t) (hm : Judges (Γ.bind t) m (.univ 1))
    (hz : Judges Γ z (Expr.subst 0 a m)) (hp : Judges Γ p (.two .ident c a)) :
    Judges Γ (along t a c m z p) (Expr.subst 0 c m) :=
  ht.transport ha hm hz hc (ht.reverse hc ha hp)
theorem alongRefl (t a m z : Expr) : Conv (along t a a m z (.one .refl a)) z :=
  .trans (.two (.refl _) (reverseRefl _ _ _)) .ind

variable (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hc : Judges Γ c (x.fn (.univ 0)))
    (hd : Judges Γ d (x.fn (.univ 0))) (hh : Judges Γ h (Map x a b))
    (hp : Judges Γ p (.two .ident c a)) (hq : Judges Γ q (.two .ident d b))
include hx ha hb hc hd hh hp hq

theorem resultTyped : Judges Γ (result x a b c d h p q) (same x c d (R x a b h)) := by
  have z := Judges.here (Γ:=Γ) (a:=x.fn (.univ 0))
  rw [wk_fn] at z
  have t := hx.fn (.typeU 0)
  have r := RTyped hx ha hb hh
  have f := sameTyped (hx.wk _) z (hb.wkFn _) (r.wkFn _)
  have g := sameTyped (hx.wk _) (hc.wkFn _) z (r.wkFn _)
  have u := seedTyped hx ha hb hh
  rw [← instFirst] at u
  have v := alongTyped t ha hc f u hp
  change Judges Γ _ (Expr.subst 0 c (first x b (R x a b h))) at v
  rw [instFirst,← instSecond x c _ b] at v
  rw [← instSecond]
  exact alongTyped t hb hd g v hq
end RSTT.FlatParameters.Derivation.Diagram38.Change
