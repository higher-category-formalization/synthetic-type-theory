import FlatParameters.ComparisonWeakening

/-! Locality descends from every flag to an arbitrary ordinary
point of a flat cube. One set of units in the initial context
suffices for all dimensions and every comparison branch. -/
namespace RSTT.FlatParameters.Probes.Descent
open TT Transpose Threshold Points Derivation.GluingHorn LICS.Mode Detection.Assembly
set_option maxRecDepth 28000
set_option maxHeartbeats 3800000
variable {Γ Δ : Env} {p : List Expr} {q : Expr}

def checks (u : Comparison.Units Γ) :=
  ∀ n, Comparison.Tests u (Clipped.shape (n+1))

theorem atPoint (u : Comparison.Units Γ) (a : Comparison.Tests u (Clipped.shape 2))
    (b : Comparison.Tests u (Clipped.shape (p.length+1)))
    (hq : Judges (Γ.lock flat) q (cubes p.length Unary.base))
    (hp : Point Γ p) : succeeds Γ (value p q) := by
  refine sorted (valueTyped hp hq.fromLock) hp ?_
  intro Δ r e l m c
  let v := changeUnits u e.lock
  have t : Comparison.Tests v (Clipped.shape 2) := changeTests e.lock (Clipped.shapeTyped _ 2) a
  have k : Comparison.Tests v (Clipped.shape ((p.map (rename r)).length + 1)) := by
    rw [List.length_map]
    exact changeTests e.lock (Clipped.shapeTyped _ _) b
  have h := changeCube hq e.lock
  rw [valueRen]
  obtain ⟨_,w⟩ := flagBounds v t k (by rw [List.length_map]; exact h) (pointRen hp e) m c
  exact inhabitedPoint (valueTyped (pointRen hp e) (by rw [List.length_map]; exact h.fromLock)) w

theorem valueAppend (p l : List Expr) (q : Expr) :
    value (p ++ l) q = value l (value p q) := by
  induction p generalizing q with
  | nil => rfl
  | cons i p ih => exact ih (.two .app q i)

def more (p : List Expr) := p.map (Expr.wk 0) ++ [.var 0]
theorem moreTyped (hp : Point Γ p) : Point (Γ.bind eye) (more p) := by
  intro x h
  rcases List.mem_append.mp h with l | r
  · exact hp.wk eye x l
  · obtain rfl := List.mem_singleton.mp r
    exact Judges.here (a:=eye)

theorem moreValue (p : List Expr) (q : Expr) :
    value (more p) (rename Nat.succ q) = Display.eval (value p q) := by
  rw [more,valueAppend,rename_succ,← value_wk]
  rfl

theorem accumulate (n : Nat) (u : Comparison.Units Γ) (a : Comparison.Tests u (Clipped.shape 2))
    (b : Comparison.Tests u (Clipped.shape (p.length+n+1)))
    (hq : Judges (Γ.lock flat) q (cubes (p.length+n) Unary.base))
    (hp : Point Γ p) :
    succeeds (coordinates n Γ) (evaluateAt n (value p q)) := by
  induction n generalizing Γ p q with
  | zero => exact atPoint u a b hq hp
  | succ n ih =>
    have e : RenOK (Γ.lock flat) ((Γ.bind eye).lock flat) Nat.succ :=
      RenOK.lock (RenOK.weak (Γ:=Γ) (μ:=plain) (b:=eye))
    have len : (more p).length + n = p.length + (n+1) := by
      simp only [more,List.length_append,List.length_map,List.length_singleton]; omega
    have k : Comparison.Tests (changeUnits u e) (Clipped.shape ((more p).length+n+1)) := by
      rw [len]
      exact changeTests e (Clipped.shapeTyped _ _) b
    have h := ih (changeUnits u e) (changeTests e (Clipped.shapeTyped _ 2) a)
      k (q:=rename Nat.succ q) (by rw [len]; exact changeCube hq e) (moreTyped hp)
    rw [moreValue] at h
    exact h

theorem underLaw (n : Nat) : under n (Unary.law.wk 0) = Unary.law := by
  have k : Unary.law.wk 0 = Unary.law := by
    rw [← rename_succ,fixedShape _ (Unary.lawTyped .empty)]
  induction n with
  | zero => exact k
  | succ n ih => rw [under,k]; exact ih

theorem atCube (n : Nat) (u : Comparison.Units Γ) (a : Comparison.Tests u (Clipped.shape 2))
    (b : Comparison.Tests u (Clipped.shape (n+1))) :
    ∃ t, Judges (Unary.context Γ n) t (Unary.testPoint n) := by
  have e : RenOK (Γ.lock flat) ((Unary.fresh Γ n).lock flat) Nat.succ := by
    have k : RenOK ((Γ.lock flat).lock flat) ((Unary.fresh Γ n).lock flat) Nat.succ :=
      RenOK.lock (RenOK.weak (Γ:=Γ.lock flat) (μ:=flat) (b:=cubes n Unary.base))
    rw [Env.lock_lock] at k
    exact @k
  have h : Judges ((Unary.fresh Γ n).lock flat) (.var 0) (cubes n Unary.base) := by
    have v : Judges ((Unary.fresh Γ n).lock flat) (.var 0) ((cubes n Unary.base).wk 0) :=
      Judges.top (LICS.Mode.bottom _)
    rw [← rename_succ,fixedShape _ (cubesTyped n (Unary.baseTyped .empty))] at v
    exact v
  have len : ([] : List Expr).length + n = n := Nat.zero_add n
  rw [Unary.testPoint,underLaw]
  exact accumulate (p:=[]) (q:=.var 0) n (changeUnits u e) (changeTests e (Clipped.shapeTyped _ 2) a)
    (by rw [len]; exact changeTests e (Clipped.shapeTyped _ _) b)
    (by rw [len]; exact h) (by intro _ h; cases h)

theorem allCubes (u : Comparison.Units Γ)
    (b : checks u) : Unary.onCubes Γ :=
  fun n => atCube n u (b 1) (b n)

end RSTT.FlatParameters.Probes.Descent
