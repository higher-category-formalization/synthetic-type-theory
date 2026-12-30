import FlatParameters.ComparisonTriangle

/-! Compare the three interval-valued observations of any flat
cube of data. Flat point tests follow by the triangle rule. -/
namespace RSTT.FlatParameters.Probes.Descent
open TT Threshold Points Transpose Derivation.GluingHorn
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000
variable {Γ : Env} {f g : Expr → Expr} {z q : Expr} {p l : List Expr} {n : Nat}

def function (f : Expr → Expr) := Expr.bind .lam Unary.base (f (.var 0))

structure Readout (f : Expr → Expr) : Prop where
  typed : ∀ {Γ : Env} {z : Expr}, Judges Γ z Unary.base → Judges Γ (f z) eye
  beta : ∀ z, Conv (.two .app (function f) z) (f z)

theorem lowerRead : Readout lower where
  typed := lowerTyped
  beta _ := .beta

theorem middleRead : Readout middle where
  typed := middleTyped
  beta _ := .beta

theorem endRead : Readout endValue where
  typed := endValueTyped
  beta _ := .beta

def observeCube (n : Nat) (f : Expr → Expr) (q : Expr) :=
  Expr.two .app (act n Unary.base (function f)) q

theorem observed (h : Readout f) (hq : Judges Γ q (cubes n Unary.base)) :
    Judges Γ (observeCube n f q) (cubes n eye) := by
  have hf : Judges Γ (function f) (Unary.base.fn eye) :=
    .lam (Unary.baseTyped Γ) (h.typed (Judges.here (a:=Unary.base)))
  exact (actTyped n (Unary.baseTyped Γ) hf).applyFn hq

theorem compute (h : Readout f) (a : n = p.length) (q : Expr) :
    Conv (value p (observeCube n f q)) (f (value p q)) := by
  subst n
  exact (actValue p Unary.base (function f) q).trans (h.beta _)

theorem orderAtFlat (r : Comparison.Units Γ) (d : Comparison.Tests r (Clipped.shape 2))
    (hf : Readout f) (hg : Readout g)
    (hq : Judges (Γ.lock .flat) q (cubes n Unary.base))
    (h : ∀ {a b : Expr}, Judges Γ b (boundsAt a) → ∃ z, Judges Γ z (below (f a) (g a))) :
    flatOrders Γ n (observeCube n f q) (observeCube n g q) := by
  intro v e hv
  subst n
  obtain ⟨_,v0⟩ := fromTriangle r d (.fst (valueTyped hv hq))
  obtain ⟨_,k⟩ := readAt (valueTyped hv hq).fromLock v0.fromLock
  obtain ⟨_,m⟩ := h k
  exact ⟨_,m.conv (belowTyped (valueTyped hv (observed hf hq)).fromLock
    (valueTyped hv (observed hg hq)).fromLock)
    (belowCongr (compute hf rfl _).symm (compute hg rfl _).symm)⟩

theorem orderAtFlag (r : Comparison.Units Γ) (d : Comparison.Tests r (Clipped.shape 2))
    (e : Comparison.Tests r (Clipped.shape (p.length + 1)))
    (hf : Readout f) (hg : Readout g)
    (hq : Judges (Γ.lock .flat) q (cubes p.length Unary.base))
    (hp : Point Γ p) (m : p.Perm l) (c : Chain Γ l)
    (h : ∀ {a b : Expr}, Judges Γ b (boundsAt a) → ∃ z, Judges Γ z (below (f a) (g a))) :
    ∃ z, Judges Γ z (below (f (value p q)) (g (value p q))) := by
  obtain ⟨_,k⟩ := onFlag r e (observed hf hq) (observed hg hq)
    (orderAtFlat r d hf hg hq h) hp m c
  have a := valueTyped hp hq.fromLock
  exact ⟨_,k.conv (belowTyped (hf.typed a) (hg.typed a))
    (belowCongr (compute hf rfl _) (compute hg rfl _))⟩

theorem flagBounds (r : Comparison.Units Γ) (d : Comparison.Tests r (Clipped.shape 2))
    (e : Comparison.Tests r (Clipped.shape (p.length + 1)))
    (hq : Judges (Γ.lock .flat) q (cubes p.length Unary.base))
    (hp : Point Γ p) (m : p.Perm l) (c : Chain Γ l) :
    ∃ z, Judges Γ z (boundsAt (value p q)) := by
  obtain ⟨_,a⟩ := orderAtFlag r d e lowerRead middleRead hq hp m c (fun h => ⟨_,.fst h⟩)
  obtain ⟨_,b⟩ := orderAtFlag r d e middleRead endRead hq hp m c (fun h => ⟨_,rightOrder h⟩)
  exact ⟨_, packTyped (valueTyped hp hq.fromLock) a b⟩

end RSTT.FlatParameters.Probes.Descent
