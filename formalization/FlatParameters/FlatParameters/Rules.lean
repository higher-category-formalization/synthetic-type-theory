import FlatParameters.Identity
import FlatParameters.UA

/-! TT rules on an annotated telescope. All modal premises see the
actual flat lock, including the function supplied to mapFlat. -/
namespace RSTT.FlatParameters
open TT LICS.Mode

inductive Judges : Env → Expr → Expr → Prop where
| var {g i a} : g.Entry i plain a → Judges g (.var i) a
| typeU {g} (n) : Judges g (.univ n) (.univ (n+1))
| basic {g} (c) : Judges g (.basic c) (basicType c 0)
| pi {g a b i j} : Judges g a (.univ i) → Judges (g.bind a) b (.univ j) →
    Judges g (.bind .pi a b) (.univ (max i j))
| sigma {g a b i j} : Judges g a (.univ i) → Judges (g.bind a) b (.univ j) →
    Judges g (.bind .sigma a b) (.univ (max i j))
| lam {g a b t i} : Judges g a (.univ i) → Judges (g.bind a) t b →
    Judges g (.bind .lam a t) (.bind .pi a b)
| app {g a b f t} : Judges g f (.bind .pi a b) → Judges g t a →
    Judges g (.two .app f t) (Expr.subst 0 t b)
| ap {g a b f x y p} : Judges g f (Expr.fn a b) → Judges g x a → Judges g y a →
    Judges g p (.two .ident x y) →
    Judges g (.two .ap f p) (.two .ident (.two .app f x) (.two .app f y))
| expand {g x y z w l r p i} :
    Judges g (.two .ident (.two .app (.bind .lam l x) z) (.two .app (.bind .lam r y) w)) (.univ i) →
    Judges g p (.two .ident (Expr.subst 0 z x) (Expr.subst 0 w y)) →
    Judges g p (.two .ident (.two .app (.bind .lam l x) z) (.two .app (.bind .lam r y) w))
| pack {g a b s t i} : Judges g (.bind .sigma a b) (.univ i) → Judges g s a →
    Judges g t (Expr.subst 0 s b) → Judges g (.pack (.bind .sigma a b) s t) (.bind .sigma a b)
| fst {g a b t} : Judges g t (.bind .sigma a b) → Judges g (.one .fst t) a
| snd {g a b t} : Judges g t (.bind .sigma a b) →
    Judges g (.one .snd t) (Expr.subst 0 (.one .fst t) b)
| ident {g a x y i} : Judges g a (.univ i) → Judges g x a → Judges g y a →
    Judges g (.two .ident x y) (.univ i)
| refl {g a x} : Judges g x a → Judges g (.one .refl x) (.two .ident x x)
| piEta {g a b f} : Judges g f (.bind .pi a b) →
    Judges g (.one .eta f) (.two .ident (.bind .lam a (.two .app (f.wk 0) (.var 0))) f)
| sum {g a b i j} : Judges g a (.univ i) → Judges g b (.univ j) →
    Judges g (.two .sum a b) (.univ (max i j))
| trunc {g a i} : Judges g a (.univ i) → Judges g (.one .trunc a) (.univ i)
| pushout {g a b c f h i j k} : Judges g a (.univ i) → Judges g b (.univ j) → Judges g c (.univ k) →
    Judges g f (Expr.fn a b) → Judges g h (Expr.fn a c) → Judges g (.two .pushout f h) (.univ (max i (max j k)))
| left {g a b c f h i} : Judges g (.two .pushout f h) (.univ i) →
    Judges g f (Expr.fn a b) → Judges g h (Expr.fn a c) → Judges g (.two .left f h) (Expr.fn b (.two .pushout f h))
| right {g a b c f h i} : Judges g (.two .pushout f h) (.univ i) →
    Judges g f (Expr.fn a b) → Judges g h (Expr.fn a c) → Judges g (.two .right f h) (Expr.fn c (.two .pushout f h))
| flat {g a i} : Judges (g.lock flat) a (.univ i) → Judges g (.one .flat a) (.univ i)
| introFlat {g a x} : Judges (g.lock flat) x a → Judges g (.one .introFlat x) (.one .flat a)
| out {g a x} : Judges g x (.one .flat a) → Judges g (.one .out x) a
| mapFlat {g a b f} : Judges (g.lock flat) f (Expr.fn a b) →
    Judges g (.one .mapFlat f) ((.one .flat a : Expr).fn (.one .flat b))
| reprT {g a i} : Judges (g.lock flat) a (.univ i) → Judges g (.one .repr a) (.univ i)
| eps {g a i} : Judges (g.lock flat) a (.univ i) → Judges g (.one .eps a) (Expr.fn (Expr.power (.one .repr a)) a)
| tiny {g a b i j} : Judges (g.lock flat) a (.univ i) → Judges (g.lock flat) b (.univ j) →
    Judges g (.two .tiny a b) (axiom8 a b)
| conv {g x a b i} : Judges g x a → Judges g b (.univ i) → Conv a b → Judges g x b
| ind {g a x i} (j : Nat) : Judges g a (.univ i) → Judges g x a →
    Judges g (.two (.ind j) a x) (indType j a x)
| split {g a b x m f j} : Judges g x (.bind .sigma a b) →
    Judges g m (Expr.fn (.bind .sigma a b) (.univ j)) → Judges g f (splitType a b m) →
    Judges g (.two .split x f) (.two .app m x)
| letFlat {g ν a b t u i j} : Cell ν plain →
    Judges (g.lock (ν ⋆ flat)) a (.univ i) →
    Judges (g.snoc ν (.one .flat a)) b (.univ j) →
    Judges (g.snoc (ν ⋆ flat) a) t (branch b) →
    Judges (g.lock ν) u (.one .flat a) →
    Judges g (.bind .letFlat u t) (Expr.subst 0 u b)
| flatId {g a x y i} : Judges (g.lock flat) a (.univ i) →
    Judges (g.lock flat) x a → Judges (g.lock flat) y a →
    Judges g (.two .flatId x y) (axiom3 i a x y)
| ua {g a b i} : Judges g a (.univ i) → Judges g b (.univ i) →
    Judges g (idToEquiv i a b) (Expr.fn (.two .ident a b) (equivType a b)) →
    Judges g (.two .ua a b) (axiom1 i a b)

/-- A valid telescope checks a μ-annotated variable's type under μ. -/
inductive Valid : Env → Prop
| empty : Valid .empty
| lock {Γ} : Valid Γ → ∀ μ, Valid (Γ.lock μ)
| snoc {Γ μ A i} : Valid Γ → Judges (Γ.lock μ) A (.univ i) → Valid (Γ.snoc μ A)

namespace Judges
variable {g : Env} {i j : Nat} {μ ν : Mode} {a x z : Expr}

theorem access (h : Judges g x z) (e : x = .var i) : g.use i plain := by
  induction h with
  | var h => cases e; exact h.2
  | expand _ _ _ ih | conv _ _ _ ih _ => exact ih e
  | _ => cases e

theorem restricted (h : Judges g x z) (e : x = .one .repr (.var i)) : g.use i .flat := by
  induction h with
  | reprT h => cases e; exact h.access rfl
  | expand _ _ _ ih | conv _ _ _ ih _ => exact ih e
  | _ => cases e

theorem ordinary_blocked : ¬ Judges (g.bind a) (.one .repr (.var 0)) z :=
  fun h => (by decide : ¬ Cell plain .flat) (Env.use_zero.mp (h.restricted rfl))

theorem scope {t : Expr} (h : Judges g t a) : Expr.inScope g.types.length t := by
  induction h <;> try simp only [Expr.inScope, Env.bind, Env.snoc, Env.lock, List.length_cons,
    Bool.and_eq_true,decide_eq_true_eq] at *
  case var h => exact TT.bound h.1
  case expand => assumption
  case pack => exact ⟨⟨by assumption,by assumption⟩,by assumption⟩
  all_goals first | assumption | rfl | exact ⟨by assumption,by assumption⟩

end Judges
end RSTT.FlatParameters
