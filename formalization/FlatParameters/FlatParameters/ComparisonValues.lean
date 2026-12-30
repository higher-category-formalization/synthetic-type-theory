import FlatParameters.ComparisonFlags

/-! Pointwise paths on two parameter lists can be used before
evaluation of a curried interval cube. -/
namespace RSTT.FlatParameters.Probes.Descent
open TT Threshold Points Comparison Transpose Detection.Assembly
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

def Equal (Γ : Env) (x y : Expr) := ∃ z, Judges Γ z (.two .ident x y)

variable {Γ : Env} {f g x y a b z : Expr} {n : Nat} {s t : Fin n → Expr}

theorem alongList (d : List (Fin n)) (hs : ∀ i, Judges Γ (s i) eye)
    (ht : ∀ i, Judges Γ (t i) eye) (h : ∀ i, Equal Γ (s i) (t i))
    (hf : Judges Γ f (cubes d.length eye)) (hg : Judges Γ g (cubes d.length eye))
    (e : Equal Γ f g) :
    Equal Γ (value (d.map s) f) (value (d.map t) g) := by
  induction d generalizing f g with
  | nil => exact e
  | cons i d ih =>
    rw [List.length_cons,cubes_succ] at hf hg
    obtain ⟨_,w⟩ := e
    obtain ⟨_,p⟩ := h i
    have a := cubesTyped d.length (Judges.basic (g:=Γ) .interval)
    have k := Walking.applyPathTyped a hf hg w (hs i)
    have r := hg.ap (hs i) (ht i) p
    exact ih (hf.applyFn (hs i)) (hg.applyFn (ht i)) ⟨_,a.concat (hf.applyFn (hs i))
      (hg.applyFn (hs i)) (hg.applyFn (ht i)) k r⟩

def changeFirst (b : Expr) := Expr.bind .lam eye (orderedPair (.var 0) (b.wk 0))
def changeSecond (a : Expr) := Expr.bind .lam eye (orderedPair (a.wk 0) (.var 0))
theorem firstBeta (x y : Expr) :
    Conv (.two .app (changeFirst y) x) (orderedPair x y) := by
  apply Conv.trans .beta
  simp only [orderedPair,Expr.subst,Expr.sub_wk]
  exact .refl _
theorem secondBeta (x y : Expr) :
    Conv (.two .app (changeSecond x) y) (orderedPair x y) := by
  apply Conv.trans .beta
  simp only [orderedPair,Expr.subst,Expr.sub_wk]
  exact .refl _

theorem pairEqual (hx : Judges Γ x eye) (hy : Judges Γ y eye) (ha : Judges Γ a eye)
    (hb : Judges Γ b eye) (l : Equal Γ x a) (r : Equal Γ y b) :
    Equal Γ (orderedPair x y) (orderedPair a b) := by
  obtain ⟨_,p⟩ := l
  obtain ⟨_,q⟩ := r
  have k : Judges Γ (changeFirst y) (eye.fn B) :=
    .lam (.basic .interval) (pairTyped .here (hy.wk eye))
  have t : Judges Γ (changeSecond a) (eye.fn B) :=
    .lam (.basic .interval) (pairTyped (ha.wk eye) .here)
  have u := (k.ap hx ha p).conv (.ident (BTyped Γ) (pairTyped hx hy) (pairTyped ha hy))
    (.two (firstBeta _ _) (firstBeta _ _))
  have v := (t.ap hy hb q).conv (.ident (BTyped Γ) (pairTyped ha hy) (pairTyped ha hb))
    (.two (secondBeta _ _) (secondBeta _ _))
  exact ⟨_,(BTyped Γ).concat (pairTyped hx hy) (pairTyped ha hy) (pairTyped ha hb) u v⟩

theorem pointAt (h : Point Γ (List.ofFn s)) (i : Fin n) : Judges Γ (s i) eye :=
  h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem pointSelect (h : ∀ i, Judges Γ (s i) eye) (d : List (Fin n)) :
    Point Γ (d.map s) := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
  exact h i

theorem readTyped (h : ∀ i, Judges Γ (s i) eye) (d : List (Fin n))
    (hf : Judges Γ f (cubes d.length eye)) : Judges Γ (value (d.map s) f) eye :=
  valueTyped (pointSelect h d) (by rw [List.length_map]; exact hf)

end RSTT.FlatParameters.Probes.Descent
