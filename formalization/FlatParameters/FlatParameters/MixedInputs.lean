import FlatParameters.MixedCubes

/-! A substitution-stable term for the universe-valued application of
the cube comparison. The dimension is n+1. -/
namespace RSTT.FlatParameters.Mixed
open TT LICS.Mode Transpose
variable {Γ : Env} {x y p h : Expr} {i : Nat}

def family (i n : Nat) :=
  (types (i+1)).snoc flat ((cubes (n+1) (.var 0)).fn (.univ i))
def context (i n : Nat) := (family i n).snoc flat ((Expr.var 2).fn (.var 1))
def generic (i n : Nat) := smallComparison i n (.var 3) (.var 2) (.var 1) (.var 0)
def term (i n : Nat) (x y p h : Expr) := sub (args x y p h) (generic i n)

theorem validContext (i n : Nat) : Valid (context i n) :=
  .snoc (.snoc (.snoc (.snoc .empty (.typeU _)) (.typeU _))
    ((cubesTyped (n+1) (second (i+1))).fn (.typeU i)))
    (((first (i+1)).wkLock _ flat).fn ((second (i+1)).wkLock _ flat))

theorem genericTyped (i n : Nat) :
    Judges (context i n) (generic i n) (statement (n+1) (.var 3) (.var 2) (.var 1) (.var 0)) := by
  have w : Judges ((family i n).lock flat) (.var 0)
      (((cubes (n+1) (.var 0)).fn (.univ i)).wk 0) := .top (bottom flat)
  have k := w.wkLock ((Expr.var 2).fn (.var 1)) flat
  simp only [wk_subst,sub_fn,sub_cubes] at k
  exact smallSections n (((first (i+1)).wkLock _ flat).wkLock _ flat)
    (((second (i+1)).wkLock _ flat).wkLock _ flat) k (.top (bottom flat))

theorem instantiation (n : Nat) (hx : Judges (Γ.lock flat) x (.univ (i+1)))
    (hy : Judges (Γ.lock flat) y (.univ (i+1)))
    (hp : Judges (Γ.lock flat) p ((cubes (n+1) y).fn (.univ i))) (hh : Judges (Γ.lock flat) h (x.fn y)) :
    SubOK (context i n) Γ (args x y p h) := by
  have e : SubOK .empty Γ (fun _ => .univ 0) := by intro k a ρ z; cases z.1
  have l : SubOK (.snoc .empty flat (.univ (i+1))) Γ (add (fun _ => .univ 0) x) :=
    extend (a := .univ (i+1)) e hx
  have r : SubOK (types (i+1)) Γ (add (add (fun _ => .univ 0) x) y) :=
    extend (a := .univ (i+1)) l hy
  have t : SubOK (family i n) Γ (add (add (add (fun _ => .univ 0) x) y) p) :=
    extend (a := (cubes (n+1) (.var 0)).fn (.univ i)) (x := p) (μ := flat) r
      (by rw [sub_fn,sub_cubes]; exact hp)
  intro k c ρ z
  exact extend (a := (Expr.var 2).fn (.var 1)) t hh z

theorem termTyped (n : Nat) (hx : Judges (Γ.lock flat) x (.univ (i+1)))
    (hy : Judges (Γ.lock flat) y (.univ (i+1)))
    (hp : Judges (Γ.lock flat) p ((cubes (n+1) y).fn (.univ i)))
    (hh : Judges (Γ.lock flat) h (x.fn y)) :
    Judges Γ (term i n x y p h) (statement (n+1) x y p h) := by
  have r := (genericTyped i n).replace (instantiation n hx hy hp hh)
  rw [sub_statement] at r
  exact r

theorem sub_term (s : Sub) (i n : Nat) (x y p h : Expr) :
    sub s (term i n x y p h) = term i n (sub s x) (sub s y) (sub s p) (sub s h) := by
  have v : sub s ∘ args x y p h = args (sub s x) (sub s y) (sub s p) (sub s h) := by
    funext j
    match j with
    | 0 | 1 | 2 | 3 | _ + 4 => rfl
  rw [term,sub_sub,v]
  rfl

end RSTT.FlatParameters.Mixed
