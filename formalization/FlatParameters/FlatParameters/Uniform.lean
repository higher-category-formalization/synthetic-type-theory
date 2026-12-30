import FlatParameters.LevelShift

/-! A level-polymorphic certificate for the rules used in the scripts.
In particular there is no rule lifting a basic constant whose declared
sort is fixed to the bottom universe. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
variable {a b c d f g m p t u x y z : Expr} {i j k : Nat} {Γ Δ : Env}

theorem shift_fn (k : Nat) (a b : Expr) :
    shift k (a.fn b) = (shift k a).fn (shift k b) := by
  simp only [Expr.fn,shift,shift_wk]

theorem shift_inv (k : Nat) (a b f : Expr) :
    shift k (invertible a b f) = invertible (shift k a) (shift k b) (shift k f) := by
  simp only [invertible,fiber,contraction,shift,shift_wk]; rfl

theorem shift_equiv (k : Nat) (a b : Expr) :
    shift k (equivType a b) = equivType (shift k a) (shift k b) := by
  simp only [equivType,shift,shift_fn,shift_inv,shift_wk]

theorem shift_id (k i : Nat) (a b : Expr) :
    shift k (idToEquiv i a b) = idToEquiv (k+i) (shift k a) (shift k b) := rfl

namespace Every
theorem var (h : Γ.Entry k .plain a) : Every Γ (.var k) a := fun _ _ r => .var (r h)
theorem typeU (i : Nat) : Every Γ (.univ i) (.univ (i+1)) := fun _ _ _ => .typeU _
theorem pi (h : Every Γ a (.univ i)) (e : Every (Γ.bind a) b (.univ j)) :
    Every Γ (.bind .pi a b) (.univ (max i j)) := by
  intro k Δ r; rw [shift, show k + max i j = max (k+i) (k+j) by omega]; exact .pi (h r) (e (r.snoc _))
theorem sigma (h : Every Γ a (.univ i)) (e : Every (Γ.bind a) b (.univ j)) :
    Every Γ (.bind .sigma a b) (.univ (max i j)) := by
  intro k Δ r; rw [shift, show k + max i j = max (k+i) (k+j) by omega]; exact .sigma (h r) (e (r.snoc _))
theorem lam (h : Every Γ a (.univ i)) (e : Every (Γ.bind a) t b) :
    Every Γ (.bind .lam a t) (.bind .pi a b) := fun _ _ r => .lam (h r) (e (r.snoc _))
theorem app (h : Every Γ f (.bind .pi a b)) (e : Every Γ x a) :
    Every Γ (.two .app f x) (Expr.subst 0 x b) := by
  intro k Δ r; rw [shift_subst]; exact .app (h r) (e r)
theorem pack (h : Every Γ (.bind .sigma a b) (.univ i)) (s : Every Γ x a)
    (t : Every Γ y (Expr.subst 0 x b)) :
    Every Γ (.pack (.bind .sigma a b) x y) (.bind .sigma a b) := by
  intro k Δ r; exact .pack (h r) (s r) (by rw [← shift_subst]; exact t r)
theorem fst (h : Every Γ x (.bind .sigma a b)) : Every Γ (.one .fst x) a :=
  fun _ _ r => .fst (h r)
theorem snd (h : Every Γ x (.bind .sigma a b)) :
    Every Γ (.one .snd x) (Expr.subst 0 (.one .fst x) b) := by
  intro k Δ r; rw [shift_subst]; exact .snd (h r)
theorem refl (h : Every Γ x a) : Every Γ (.one .refl x) (.two .ident x x) :=
  fun _ _ r => .refl (h r)
theorem piEta (h : Every Γ f (.bind .pi a b)) :
    Every Γ (.one .eta f) (.two .ident (.bind .lam a (.two .app (f.wk 0) (.var 0))) f) := by
  intro k Δ r; simp only [shift,shift_wk]; exact .piEta (h r)
theorem ident (h : Every Γ a (.univ i)) (l : Every Γ x a) (u : Every Γ y a) :
    Every Γ (.two .ident x y) (.univ i) := fun _ _ r => .ident (h r) (l r) (u r)
theorem ap (h : Every Γ f (a.fn b)) (l : Every Γ x a) (u : Every Γ y a)
    (e : Every Γ p (.two .ident x y)) :
    Every Γ (.two .ap f p) (.two .ident (.two .app f x) (.two .app f y)) := by
  intro k Δ r
  exact .ap (b := shift k b) (by rw [← shift_fn]; exact h r) (l r) (u r) (e r)
theorem conv (h : Every Γ t a) (e : Every Γ b (.univ i)) (c : Conv a b) :
    Every Γ t b := fun _ _ r => .conv (h r) (e r) (computation c _)
theorem ind (j : Nat) (h : Every Γ a (.univ i)) (l : Every Γ x a) :
    Every Γ (.two (.ind j) a x) (indType j a x) := by
  intro k Δ r
  have step := Judges.ind (k+j) (h r) (l r)
  simp only [indType,motive,identAt,evaluate,shift,shift_wk,shift_fn] at *
  exact step
theorem split (h : Every Γ x (.bind .sigma a b)) (l : Every Γ m ((Expr.bind .sigma a b).fn (.univ j)))
    (e : Every Γ f (splitType a b m)) :
    Every Γ (.two .split x f) (.two .app m x) := by
  intro k Δ r
  have one := l r
  have two := e r
  rw [shift_fn] at one
  simp only [splitType,shift,shift_wk] at two
  exact .split (h r) one two
theorem univalence (h : Every Γ a (.univ i)) (l : Every Γ b (.univ i)) :
    Every Γ (.two .ua a b) (axiom1 i a b) := by
  intro k Δ r
  simp only [axiom1,shift_inv,shift_id,shift_equiv]
  exact Canonical.univalence (h r) (l r)
theorem typed (h : Every Γ a (.univ i)) (l : Every Γ b (.univ i)) :
    Every Γ (idToEquiv i a b) ((Expr.two .ident a b).fn (equivType a b)) := by
  intro k Δ r
  rw [shift_id,shift_fn,shift_equiv]
  exact Canonical.typed (h r) (l r)

theorem flat (h : Every (Γ.lock .flat) a (.univ i)) :
    Every Γ (.one .flat a) (.univ i) := fun _ _ r => .flat (h (r.lock _))
theorem introFlat (h : Every (Γ.lock .flat) x a) :
    Every Γ (.one .introFlat x) (.one .flat a) := fun _ _ r => .introFlat (h (r.lock _))
theorem out (h : Every Γ x (.one .flat a)) :
    Every Γ (.one .out x) a := fun _ _ r => .out (h r)
theorem reprT (h : Every (Γ.lock .flat) a (.univ i)) :
    Every Γ (.one .repr a) (.univ i) := fun _ _ r => .reprT (h (r.lock _))
theorem eps (h : Every (Γ.lock .flat) a (.univ i)) :
    Every Γ (.one .eps a) (Expr.fn (Expr.power (.one .repr a)) a) := by
  intro k Δ r
  simp only [shift_fn,Expr.power,shift]
  exact .eps (h (r.lock _))
theorem tiny (h : Every (Γ.lock .flat) a (.univ i)) (l : Every (Γ.lock .flat) b (.univ j)) :
    Every Γ (.two .tiny a b) (axiom8 a b) := by
  intro k Δ r
  simp only [axiom8,shift_inv,source,target,action,underlying,powMap,shift_fn,Expr.power,shift,shift_wk]
  exact .tiny (h (r.lock _)) (l (r.lock _))

end Every
end RSTT.FlatParameters.Derivation
