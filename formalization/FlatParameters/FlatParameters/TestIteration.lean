import FlatParameters.TestPredicate
import FlatParameters.FlatInputs

/-! Iterating preservation of propositionality in the same universe.
At every step the inner proof is available under a fresh flat lock. -/
namespace RSTT.FlatParameters.Test
open TT LICS.Mode Transpose
variable {Γ : Env} {y p c : Expr} {i : Nat}

def iteratedProof (i : Nat) : Nat → Expr → Expr → Expr → Expr
| 0, _, _, c => c
| n+1, y, p, c => predicateProof i y (iterated n y.power p) (iteratedProof i n y.power p c)

theorem iteratedProp (n : Nat) (hy : Judges (Γ.lock flat) y (.univ i))
    (hp : Judges (Γ.lock flat) p ((cubes n y).fn (.univ i)))
    (hc : Judges (Γ.lock flat) c (pointwise (cubes n y) p)) :
    Judges Γ (iteratedProof i n y p c) (pointwise y (iterated n y p)) := by
  induction n generalizing Γ y with
  | zero => exact hc.fromLock
  | succ n ih =>
    exact predicateProp hy (iteratedTyped n hy.power.again hp.again)
      (ih hy.power.again hp.again hc.again)

/- The telescope has independent levels for the base and the values.
In particular the final input gives a proof of pointwise propositionality,
rather than an assumption about the transposed family. -/
def base (i : Nat) := Env.empty.snoc flat (.univ i)
def family (i j n : Nat) := (base i).snoc flat ((cubes n (.var 0)).fn (.univ j))
def inputs (i j n : Nat) := (family i j n).snoc flat (pointwise (cubes n (.var 1)) (.var 0))

theorem baseVar (i : Nat) : Judges ((base i).lock flat) (.var 0) (.univ i) := .top (bottom flat)

theorem familyVar (i j n : Nat) :
    Judges ((family i j n).lock flat) (.var 0) ((cubes n (.var 1)).fn (.univ j)) := by
  have k : Judges ((family i j n).lock flat) (.var 0)
      (((cubes n (.var 0)).fn (.univ j)).wk 0) := .top (bottom flat)
  simp only [wk_subst,sub_fn,sub_cubes] at k
  exact k

theorem valid (i j n : Nat) : Valid (inputs i j n) := by
  have t := (baseVar i).wkLock ((cubes n (.var 0)).fn (.univ j)) flat
  exact .snoc (.snoc (.snoc .empty (.typeU i)) ((cubesTyped n (baseVar i)).fn (.typeU j)))
    (pointwiseTyped (cubesTyped n t) (familyVar i j n))

theorem varY (i j n : Nat) :
    Judges ((inputs i j n).lock flat) (.var 2) (.univ i) :=
  ((baseVar i).wkLock _ flat).wkLock _ flat

theorem varP (i j n : Nat) :
    Judges ((inputs i j n).lock flat) (.var 1) ((cubes n (.var 2)).fn (.univ j)) := by
  have k := (familyVar i j n).wkLock (pointwise (cubes n (.var 1)) (.var 0)) flat
  simp only [wk_subst,sub_fn,sub_cubes] at k
  exact k

theorem varC (i j n : Nat) :
    Judges ((inputs i j n).lock flat) (.var 0) (pointwise (cubes n (.var 2)) (.var 1)) := by
  have k : Judges ((inputs i j n).lock flat) (.var 0)
      ((pointwise (cubes n (.var 1)) (.var 0)).wk 0) := .top (bottom flat)
  simp only [wk_subst,sub_pointwise,sub_cubes] at k
  exact k

def args (y p c : Expr) := add (add (add (fun _ => .univ 0) y) p) c

theorem argsOK (n : Nat) {j : Nat} (hy : Judges (Γ.lock flat) y (.univ i))
    (hp : Judges (Γ.lock flat) p ((cubes n y).fn (.univ j)))
    (hc : Judges (Γ.lock flat) c (pointwise (cubes n y) p)) :
    SubOK (inputs i j n) Γ (args y p c) := by
  have e : SubOK .empty Γ (fun _ => .univ 0) := by intro k a ρ z; cases z.1
  have l : SubOK (base i) Γ (add (fun _ => .univ 0) y) := extend (a:=.univ i) e hy
  have r : SubOK (family i j n) Γ (add (add (fun _ => .univ 0) y) p) :=
    extend (μ:=flat) (x:=p) (a:=(cubes n (.var 0)).fn (.univ j)) l
      (by rw [sub_fn,sub_cubes]; exact hp)
  intro k a ρ z
  exact extend (μ:=flat) (x:=c) (a:=pointwise (cubes n (.var 1)) (.var 0)) r
    (by rw [sub_pointwise,sub_cubes]; exact hc) z

theorem sub_args (s : Sub) (y p c : Expr) :
    sub s ∘ args y p c = args (sub s y) (sub s p) (sub s c) := by
  funext k
  match k with
  | 0 | 1 | 2 | _+3 => rfl

def uniform (i n : Nat) (y p c : Expr) :=
  sub (args y p c) (iteratedProof i n (.var 2) (.var 1) (.var 0))

theorem sub_uniform (s : Sub) (i n : Nat) (y p c : Expr) :
    sub s (uniform i n y p c) = uniform i n (sub s y) (sub s p) (sub s c) := by
  rw [uniform,sub_sub,sub_args]
  rfl

theorem uniformTyped (n : Nat) (hy : Judges (Γ.lock flat) y (.univ i))
    (hp : Judges (Γ.lock flat) p ((cubes n y).fn (.univ i)))
    (hc : Judges (Γ.lock flat) c (pointwise (cubes n y) p)) :
    Judges Γ (uniform i n y p c) (pointwise y (iterated n y p)) := by
  have k := iteratedProp n (varY i i n) (varP i i n) (varC i i n)
  have t := k.replace (argsOK n hy hp hc)
  rw [sub_pointwise,sub_iterated] at t
  exact t

end RSTT.FlatParameters.Test
