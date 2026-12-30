import FlatParameters.Diagram38ChangeAlong

/-! Move the two endpoints of the map and recover an equality of full arrow records. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Change
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open RelativeGluing (Map sub_Map)
variable {Γ : Env} {x a b c d h p q r : Expr}

def move (x a b c d h p q : Expr) := Expr.one .fst (result x a b c d h p q)
def equality (x a b c d h p q : Expr) := Expr.one .snd (result x a b c d h p q)

section
variable (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hc : Judges Γ c (x.fn (.univ 0)))
    (hd : Judges Γ d (x.fn (.univ 0))) (hh : Judges Γ h (Map x a b))
    (hp : Judges Γ p (.two .ident c a)) (hq : Judges Γ q (.two .ident d b))
include hx ha hb hc hd hh hp hq

theorem moveTyped : Judges Γ (move x a b c d h p q) (Map x c d) :=
  (resultTyped hx ha hb hc hd hh hp hq).fst

theorem recordPath : Judges Γ (equality x a b c d h p q)
    (.two .ident (R x c d (move x a b c d h p q)) (R x a b h)) := by
  have t := (resultTyped hx ha hb hc hd hh hp hq).snd
  rw [inst_body] at t
  exact t
end

theorem resultRefl (x a b h : Expr) :
    Conv (result x a b a b h (.one .refl a) (.one .refl b)) (seed x a b h) :=
  .trans (alongRefl _ _ _ _) (alongRefl _ _ _ _)

theorem moveRefl (x a b h : Expr) : Conv (move x a b a b h (.one .refl a) (.one .refl b)) h :=
  .trans (.one (resultRefl x a b h)) .fst

theorem recordRefl (x a b h : Expr) :
    Conv (equality x a b a b h (.one .refl a) (.one .refl b)) (.one .refl (R x a b h)) :=
  .trans (.one (resultRefl x a b h)) .snd

theorem sub_result (s : Sub) (x a b c d h p q : Expr) :
    sub s (result x a b c d h p q) =
      result (sub s x) (sub s a) (sub s b) (sub s c) (sub s d) (sub s h) (sub s p) (sub s q) := by
  simp only [result,along,transport_sub,reverse_sub,first,second,sub_fn,sub_seed,sub_same,
    sub_wk,sub_R,sub]; rfl
theorem sub_move (s : Sub) (x a b c d h p q : Expr) :
    sub s (move x a b c d h p q) =
      move (sub s x) (sub s a) (sub s b) (sub s c) (sub s d) (sub s h) (sub s p) (sub s q) := by
  rw [move,sub,sub_result]; rfl
theorem sub_equality (s : Sub) (x a b c d h p q : Expr) :
    sub s (equality x a b c d h p q) =
      equality (sub s x) (sub s a) (sub s b) (sub s c) (sub s d) (sub s h) (sub s p) (sub s q) := by
  rw [equality,sub,sub_result]; rfl

def inputs (x a b c d h p q : Expr) : Sub
  | 0 => q
  | 1 => p
  | 2 => h
  | 3 => d
  | 4 => c
  | 5 => b
  | 6 => a
  | 7 => x
  | _+8 => .univ 0
section
variable {x' a' b' c' d' h' p' q' : Expr}
    (hx : Conv x x') (ha : Conv a a') (hb : Conv b b') (hc : Conv c c')
    (hd : Conv d d') (hh : Conv h h') (hp : Conv p p') (hq : Conv q q')
include hx ha hb hc hd hh hp hq

theorem resultCongr : Conv (result x a b c d h p q) (result x' a' b' c' d' h' p' q') := by
  have t := convSub (s:=inputs x a b c d h p q) (t:=inputs x' a' b' c' d' h' p' q')
    (by intro i; match i with
        | 0 => exact hq
        | 1 => exact hp
        | 2 => exact hh
        | 3 => exact hd
        | 4 => exact hc
        | 5 => exact hb
        | 6 => exact ha
        | 7 => exact hx
        | _+8 => exact .refl _)
    (result (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
  rw [sub_result,sub_result] at t
  exact t
theorem moveCongr : Conv (move x a b c d h p q) (move x' a' b' c' d' h' p' q') :=
  .one (resultCongr hx ha hb hc hd hh hp hq)
theorem equalityCongr :
    Conv (equality x a b c d h p q) (equality x' a' b' c' d' h' p' q') :=
  .one (resultCongr hx ha hb hc hd hh hp hq)
end
end RSTT.FlatParameters.Derivation.Diagram38.Change
