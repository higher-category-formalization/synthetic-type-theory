import FlatParameters.Diagram38Change
import FlatParameters.Glue38Rebuild

/-! The changed endpoints give the same glued family. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Change.Client
open TT
open RelativeGluing (Map)
variable {Γ : Env} {x a b c d h p q : Expr}
example (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hc : Judges Γ c (x.fn (.univ 0)))
    (hd : Judges Γ d (x.fn (.univ 0))) (hh : Judges Γ h (Map x a b))
    (hp : Judges Γ p (.two .ident c a)) (hq : Judges Γ q (.two .ident d b)) :
    Judges Γ (rebuildPath x (equality x a b c d h p q)) (.two .ident
      (rebuild x (R x c d (Change.move x a b c d h p q))) (rebuild x (R x a b h))) :=
  sameRebuild hx (RTyped hx hc hd (moveTyped hx ha hb hc hd hh hp hq))
    (RTyped hx ha hb hh) (recordPath hx ha hb hc hd hh hp hq)

example (s : Sub) (x a b h : Expr) :
    Conv (sub s (Change.move x a b a b h (.one .refl a) (.one .refl b))) (sub s h) := by
  rw [sub_move,sub,sub]
  exact moveRefl _ _ _ _

example (x a b h : Expr) :
    Conv (rebuildPath x (equality x a b a b h (.one .refl a) (.one .refl b)))
      (.one .refl (rebuild x (R x a b h))) :=
  .trans (.two (.refl _) (recordRefl x a b h))
    (.trans .apRefl (.one (rebuildBeta _ _)))
end RSTT.FlatParameters.Derivation.Diagram38.Change.Client
