import FlatParameters.HomPairRestriction

/-! Instantiate the comparison on arbitrary open endpoint data in Uₙ. -/
namespace RSTT.FlatParameters.Derivation.HomEndpoints
open TT
set_option maxRecDepth 30000
set_option maxHeartbeats 5500000
namespace General

def endpoint (x a b : Expr) := Expr.pack (Products.pairOf x x) a b
def constraints (u v a b : Expr) := Products.pairOf (.two .ident u a) (.two .ident v b)
def same (s x l r a b : Expr) := Expr.bind .sigma s
  (.two .ident (endpoint (x.wk 0) (Display.eval l) (Display.eval r))
    (endpoint (x.wk 0) (a.wk 0) (b.wk 0)))
def each (s l r a b : Expr) := Expr.bind .sigma s
  (constraints (Display.eval l) (Display.eval r) (a.wk 0) (b.wk 0))
def compare (s x l r a b : Expr) := equivType (same s x l r a b) (each s l r a b)

theorem sub_endpoint (σ : Sub) (x a b : Expr) :
    sub σ (endpoint x a b) = endpoint (sub σ x) (sub σ a) (sub σ b) := by
  rw [endpoint,sub,Products.sub_pairOf]; rfl
theorem sub_constraints (σ : Sub) (u v a b : Expr) :
    sub σ (constraints u v a b) = constraints (sub σ u) (sub σ v) (sub σ a) (sub σ b) := by
  simp only [constraints,Products.sub_pairOf,sub]
theorem sub_compare (σ : Sub) (s x l r a b : Expr) :
    sub σ (compare s x l r a b) =
      compare (sub σ s) (sub σ x) (sub σ l) (sub σ r) (sub σ a) (sub σ b) := by
  simp only [compare,sub_equivType,same,each,sub,sub_endpoint,sub_constraints,Display.eval,sub_wk]
  rfl

def fifth (s x l r a : Expr) :=
  Expr.bind .pi x (compare (s.wk 0) (x.wk 0) (l.wk 0) (r.wk 0) (a.wk 0) (.var 0))
def fourth (s x l r : Expr) :=
  Expr.bind .pi x (fifth (s.wk 0) (x.wk 0) (l.wk 0) (r.wk 0) (.var 0))
def third (s x l : Expr) :=
  Expr.bind .pi (s.fn x) (fourth (s.wk 0) (x.wk 0) (l.wk 0) (.var 0))
def second (s x : Expr) :=
  Expr.bind .pi (s.fn x) (third (s.wk 0) (x.wk 0) (.var 0))
def first (n : Nat) (s : Expr) := Expr.bind .pi (.univ n) (second (s.wk 0) (.var 0))

theorem sub_fifth (σ : Sub) (s x l r a : Expr) : sub σ (fifth s x l r a) =
    fifth (sub σ s) (sub σ x) (sub σ l) (sub σ r) (sub σ a) := by
  simp only [fifth,sub,sub_compare,sub_wk]; rfl
theorem sub_fourth (σ : Sub) (s x l r : Expr) : sub σ (fourth s x l r) =
    fourth (sub σ s) (sub σ x) (sub σ l) (sub σ r) := by
  simp only [fourth,sub,sub_fifth,sub_wk]; rfl
theorem sub_third (σ : Sub) (s x l : Expr) :
    sub σ (third s x l) = third (sub σ s) (sub σ x) (sub σ l) := by
  simp only [third,sub,sub_fn,sub_fourth,sub_wk]; rfl
theorem sub_second (σ : Sub) (s x : Expr) :
    sub σ (second s x) = second (sub σ s) (sub σ x) := by
  simp only [second,sub,sub_fn,sub_third,sub_wk]; rfl
theorem sub_first (σ : Sub) (n : Nat) (s : Expr) :
    sub σ (first n s) = first n (sub σ s) := by
  simp only [first,sub,sub_second,sub_wk]; rfl

def compareOp (n : Nat) (s x l r a b : Expr) :=
  evaluate (evaluate (evaluate (Paths.bothOp n) s x) l r) a b
theorem compareTyped {Γ : Env} {n : Nat} {s x l r a b : Expr}
    (hs : Judges Γ s (.univ n)) (hx : Judges Γ x (.univ n))
    (hl : Judges Γ l (s.fn x)) (hr : Judges Γ r (s.fn x))
    (ha : Judges Γ a x) (hb : Judges Γ b x) :
    Judges Γ (compareOp n s x l r a b) (compare s x l r a b) := by
  have h : Judges Γ (Paths.bothOp n) (.bind .pi (.univ n) (first n (.var 0))) :=
    Paths.bothTyped Γ n
  have f := h.app hs
  rw [← sub_replace,sub_first] at f
  change Judges Γ _ (first n s) at f
  have g := f.app hx
  rw [← sub_replace,sub_second,sub_replace,Expr.sub_wk] at g
  change Judges Γ _ (second s x) at g
  have k := g.app hl
  rw [← sub_replace,sub_third] at k
  simp only [sub_replace,Expr.sub_wk] at k
  change Judges Γ _ (third s x l) at k
  have d := k.app hr
  rw [← sub_replace,sub_fourth] at d
  simp only [sub_replace,Expr.sub_wk] at d
  change Judges Γ _ (fourth s x l r) at d
  have y := d.app ha
  rw [← sub_replace,sub_fifth] at y
  simp only [sub_replace,Expr.sub_wk] at y
  change Judges Γ _ (fifth s x l r a) at y
  have z := y.app hb
  rw [← sub_replace,sub_compare] at z
  simp only [sub_replace,Expr.sub_wk] at z
  exact z

end General
end RSTT.FlatParameters.Derivation.HomEndpoints
