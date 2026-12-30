import FlatParameters.PropTranspose

/-! The universe application of Lemma 10. For an input valued in
HProp i and a base in U(i+1), transposition yields HProp (i+1)
in positive dimensions. At dimension zero use the original input. -/
namespace RSTT.FlatParameters.HProp
open TT LICS.Mode Transpose
variable {Γ : Env} {x y f h : Expr} {i : Nat}

def oneArg (a : Expr) := add (fun _ => .univ 0) a
def identity (i : Nat) (a : Expr) := sub (oneArg a) (Equiv.identity i (.var 0))

theorem sub_identity (s : Sub) (i : Nat) (a : Expr) :
    sub s (identity i a) = identity i (sub s a) := by
  have u : sub s ∘ oneArg a = oneArg (sub s a) := by
    funext k; cases k <;> rfl
  rw [identity,sub_sub,u]; rfl

theorem identityTyped {a : Expr} (ha : Judges Γ a (.univ i)) :
    Judges Γ (identity i a) (equivType a a) := by
  have e : SubOK .empty Γ (fun _ => .univ 0) := by intro k b ρ z; cases z.1
  have t : SubOK (Env.empty.bind (.univ i)) Γ (oneArg a) :=
    extend (μ:=plain) (x:=a) (a:=.univ i) e ha
  have v := (Equiv.identityTyped (Judges.here (a:=.univ i))).replace t
  rw [sub_equivType] at v
  exact v

def level (i : Nat) : Nat → Nat
| 0 => i
| _+1 => i+1

def small (i : Nat) : Nat → Expr → Expr → Expr
| 0, _, f => f
| n+1, y, f =>
    let a := cubes (n+1) y
    let p := values a f
    combine (i+1) y (iterated (n+1) y p) (Mixed.propTerm i n y p (proof a f))

def smallComparison (i : Nat) : Nat → Expr → Expr → Expr → Expr → Expr
| 0, x, _, f, h => identity (i+1) (.one .flat (sectionType x f h))
| n+1, x, y, f, h => Mixed.term i n x y (values (cubes (n+1) y) f) h

theorem sub_small (s : Sub) (i n : Nat) (y f : Expr) :
    sub s (small i n y f) = small i n (sub s y) (sub s f) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [small,sub_combine,sub_iterated,Mixed.sub_propTerm,sub_proof,sub_values,sub_cubes]

theorem sub_smallComparison (s : Sub) (i n : Nat) (x y f h : Expr) :
    sub s (smallComparison i n x y f h) =
      smallComparison i n (sub s x) (sub s y) (sub s f) (sub s h) := by
  cases n with
  | zero => simp only [smallComparison,sub_identity,sub,sub_sectionType]
  | succ n => simp only [smallComparison,Mixed.sub_term,sub_values,sub_cubes]

theorem smallTyped (n : Nat) (hy : Judges (Γ.lock flat) y (.univ (i+1)))
    (hf : Judges (Γ.lock flat) f ((cubes n y).fn (code i))) :
    Judges (Γ.lock flat) (small i n y f) (y.fn (code (level i n))) := by
  cases n with
  | zero => exact hf
  | succ n =>
    have ha := cubesTyped (n+1) hy
    have hp := valuesTyped ha hf
    exact combineTyped hy (Mixed.iterate n hy.again hp.again)
      (Mixed.propTermTyped n hy.again hp.again (proofTyped ha hf).again)

theorem smallComparisonTyped (n : Nat) (hx : Judges (Γ.lock flat) x (.univ (i+1)))
    (hy : Judges (Γ.lock flat) y (.univ (i+1)))
    (hf : Judges (Γ.lock flat) f ((cubes n y).fn (code i)))
    (hh : Judges (Γ.lock flat) h (x.fn y)) :
    Judges Γ (smallComparison i n x y f h) (comparisonType n x f (small i n y f) h) := by
  cases n with
  | zero =>
    have k := sectionTypeTyped hx hf hh
    rw [Nat.max_eq_left (Nat.le_succ _)] at k
    exact identityTyped (.flat k)
  | succ n =>
    have ha := cubesTyped (n+1) hy
    have hp := valuesTyped ha hf
    exact via (n+1) hx hy hf hh (Mixed.iterate n hy.again hp.again)
      (Mixed.propTermTyped n hy.again hp.again (proofTyped ha hf).again)
      (Mixed.termTyped n hx hy hp hh)

/-- A flat predicate on cubes of a universe gives one flat predicate on
that universe, independent of the later choice of X and the name h. -/
theorem lemma10At (n : Nat)
    (hf : Judges (Γ.lock flat) f ((cubes n (.univ i)).fn (code i))) :
    Judges (Γ.lock flat) (small i n (.univ i) f) ((Expr.univ i).fn (code (level i n))) ∧
      ∀ {x h}, Judges (Γ.lock flat) x (.univ (i+1)) → Judges (Γ.lock flat) h (x.fn (.univ i)) →
        Judges Γ (smallComparison i n x (.univ i) f h)
          (comparisonType n x f (small i n (.univ i) f) h) :=
  ⟨smallTyped n (.typeU i) hf, fun hx hh => smallComparisonTyped n hx (.typeU i) hf hh⟩

end RSTT.FlatParameters.HProp
