import FlatParameters.Conversion

/-! Why the raw conversion relation must not contain unrestricted η.
Both of the endpoint functions can be well typed. The common
intermediate need not be. -/
namespace RSTT.FlatParameters.Pilot
open TT

def constAt (a x : Expr) := Expr.bind .lam a (x.wk 0)

/-- Any relation extending ordinary conversions by unrestricted η,
symmetry, transitivity and congruence of Id identifies these types. -/
theorem erase_domain
    (R : Expr → Expr → Prop)
    (regular : ∀ {x y}, Conv x y → R x y)
    (trans : ∀ {x y z}, R x y → R y z → R x z)
    (idCongr : ∀ {x y z w}, R x z → R y w → R (.two .ident x y) (.two .ident z w))
    (eta : ∀ (a f : Expr), R (.bind .lam a (.two .app (f.wk 0) (.var 0))) f)
    (a b x y : Expr) :
    R (.two .ident (constAt a x) (constAt a y)) (.two .ident (constAt b x) (constAt b y)) := by
  have collapse (v : Expr) : R (constAt a v) (constAt b v) := by
    apply trans _ (eta a (constAt b v))
    apply regular
    apply Conv.symm
    refine Conv.bind (.refl a) ?_
    change Conv (.two .app (.bind .lam (b.wk 0) (Expr.wk 1 (v.wk 0))) (.var 0)) (v.wk 0)
    rw [Expr.wk_wk v (Nat.le_refl 0)]
    exact Conv.beta.trans (by rw [Expr.sub_wk];exact .refl _)
  exact idCongr (collapse x) (collapse y)

def probe (a : Form) := Form.eq (Form.lam a (fun _ => Form.lo)) (Form.lam a (fun _ => Form.hi))

example : Has [] (probe (Form.constant .empty) 0) (.univ 0) := checked 20 rfl
example : Has [] (probe (Form.constant .unit) 0) (.univ 0) := checked 20 rfl
example : probe (Form.constant .empty) 0 ≠ probe (Form.constant .unit) 0 := by decide

end RSTT.FlatParameters.Pilot
