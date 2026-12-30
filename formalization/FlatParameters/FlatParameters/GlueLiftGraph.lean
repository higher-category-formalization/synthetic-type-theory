import FlatParameters.RelativeGlueApplication

/-! Instantiate the parameters X, F, G, h of a universal family
rule while keeping its arbitrary body open under four binders. -/
namespace RSTT.FlatParameters.Derivation.GlueLift
open TT RelativeGluing
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

def arrows (n : Nat) (body : Expr) :=
  Expr.bind .pi (.univ n) (.bind .pi ((Expr.var 0).fn (.univ 0))
    (.bind .pi ((Expr.var 1).fn (.univ 0)) (.bind .pi (Map (.var 2) (.var 1) (.var 0)) body)))

def atFamily (x f g h : Expr) : Sub :=
  sub (replaceAt 0 h) ∘ sub (lift (replaceAt 0 g)) ∘
    sub (lift (lift (replaceAt 0 f))) ∘ lift (lift (lift (replaceAt 0 x)))

theorem cancel (f x : Expr) : sub (replaceAt 0 f) (x.wk 0) = x := by
  rw [sub_replace,Expr.sub_wk]

theorem applyGraph {Γ : Env} {x f g h k body : Expr} {n : Nat}
    (hk : Judges Γ k (arrows n body))
    (hx : Judges Γ x (.univ n)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g)) :
    Judges Γ (evaluate (evaluate k x f) g h) (sub (atFamily x f g h) body) := by
  have a := hk.app hx
  simp only [← sub_replace,sub,sub_fn,sub_Map,lift] at a
  have b := a.app hf
  simp only [← sub_replace,sub,sub_fn,sub_Map,lift,sub_wk,cancel] at b
  have c := b.app hg
  simp only [← sub_replace,sub,sub_Map,cancel] at c
  have d := c.app hh
  rw [← sub_replace] at d
  simp only [sub_sub] at d
  exact d

variable (x f g h : Expr)
theorem atBase : atFamily x f g h 3 = x := by
  simp only [atFamily, Function.comp_apply,lift,sub_wk,cancel]; rfl
theorem atSource : atFamily x f g h 2 = f := by
  change sub (replaceAt 0 h) (sub (lift (replaceAt 0 g)) ((f.wk 0).wk 0)) = f
  rw [sub_wk,cancel,cancel]
theorem atTarget : atFamily x f g h 1 = g := by
  exact cancel h g
theorem atMap : atFamily x f g h 0 = h := rfl

end RSTT.FlatParameters.Derivation.GlueLift
