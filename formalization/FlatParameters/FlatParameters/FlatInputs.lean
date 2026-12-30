import FlatParameters.CubeSections

/-! A genuine open telescope for the universal section comparison.
Parameters in order are X, Y, P and the name h. -/
namespace RSTT.FlatParameters.Transpose
open TT LICS.Mode
variable {Γ Δ : Env} {x y p h a : Expr} {i n : Nat} {μ : Mode}

def add (s : Sub) (x : Expr) : Sub
  | 0 => x
  | j+1 => s j

theorem extend {s : Sub} (e : SubOK Γ Δ s) (u : Judges (Δ.lock μ) x (sub s a)) :
    SubOK (Γ.snoc μ a) Δ (add s x) := by
  have v : add s x = sub (replaceAt 0 x) ∘ lift s := by
    funext j
    cases j with
    | zero => rfl
    | succ j => simp only [add,Function.comp_apply,lift,sub_replace,Expr.sub_wk]
  rw [v]
  intro k c ρ z
  exact SubOK.comp (e.under (μ := μ) (b := a)) (SubOK.single u) z

def types (i : Nat) := (Env.empty.snoc flat (.univ i)).snoc flat (.univ i)
def data (i n : Nat) := (types i).snoc flat ((cubes n (.var 0)).fn (.univ i))
def inputs (i n : Nat) := (data i n).snoc flat ((Expr.var 2).fn (.var 1))

theorem first (i : Nat) : Judges ((types i).lock flat) (.var 1) (.univ i) :=
  .var ⟨rfl,⟨Nat.lt_succ_self 1,bottom flat⟩⟩
theorem second (i : Nat) : Judges ((types i).lock flat) (.var 0) (.univ i) :=
  .top (bottom flat)

theorem validInputs (i n : Nat) : Valid (inputs i n) :=
  .snoc (.snoc (.snoc (.snoc .empty (.typeU i)) (.typeU i))
    ((cubesTyped n (second i)).fn (.typeU i)))
    (((first i).wkLock _ flat).fn ((second i).wkLock _ flat))

theorem variableP (i n : Nat) :
    Judges ((inputs i n).lock flat) (.var 1) ((cubes n (.var 2)).fn (.univ i)) := by
  have v : Judges ((data i n).lock flat) (.var 0)
      (((cubes n (.var 0)).fn (.univ i)).wk 0) := .top (bottom flat)
  have k := v.wkLock ((Expr.var 2).fn (.var 1)) flat
  simp only [wk_subst,sub_fn,sub_cubes] at k
  exact k

def universal (i n : Nat) := comparisonAt i n (.var 3) (.var 2) (.var 1) (.var 0)

def statement (n : Nat) (x y p h : Expr) :=
  equivType (.one .flat (Display.sections x (iterated n y p) h))
    (.one .flat (tested n x p h))

theorem universalTyped (i n : Nat) :
    Judges (inputs i n) (universal i n) (statement n (.var 3) (.var 2) (.var 1) (.var 0)) :=
  cubeSections n (((first i).wkLock _ flat).wkLock _ flat)
    (((second i).wkLock _ flat).wkLock _ flat) (variableP i n) (.top (bottom flat))

def args (x y p h : Expr) := add (add (add (add (fun _ => .univ 0) x) y) p) h

theorem argsOK (n : Nat) (hx : Judges (Γ.lock flat) x (.univ i))
    (hy : Judges (Γ.lock flat) y (.univ i)) (hp : Judges (Γ.lock flat) p ((cubes n y).fn (.univ i)))
    (hh : Judges (Γ.lock flat) h (x.fn y)) :
    SubOK (inputs i n) Γ (args x y p h) := by
  have e : SubOK .empty Γ (fun _ => .univ 0) := by intro k a ρ z; cases z.1
  have l : SubOK (.snoc .empty flat (.univ i)) Γ (add (fun _ => .univ 0) x) := extend (a := .univ i) e hx
  have r : SubOK (types i) Γ (add (add (fun _ => .univ 0) x) y) := extend (a := .univ i) l hy
  have t : SubOK (data i n) Γ (add (add (add (fun _ => .univ 0) x) y) p) := extend (a := (cubes n (.var 0)).fn (.univ i)) (x := p) (μ := flat) r
    (by rw [sub_fn,sub_cubes]; exact hp)
  intro k c ρ z
  exact extend (a := (Expr.var 2).fn (.var 1)) t hh z

end RSTT.FlatParameters.Transpose
