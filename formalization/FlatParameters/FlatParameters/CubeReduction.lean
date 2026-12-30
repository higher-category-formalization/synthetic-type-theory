import FlatParameters.CubeExtension

/-! Input tests and a continuation for the single invocation of Axiom 6
for a proposition-valued family. Both are typed before adding the rule. -/
namespace RSTT.FlatParameters.Detection
open TT LICS.Mode
variable {Γ : Env} {b p c h t e y : Expr} {i j : Nat}

def projectionTest (n : Nat) (b p : Expr) := test n (Display.total b p) b (Display.fst b p)
def projectionTests (n : Nat) (b p h c t : Expr) :=
  tests n (Display.total b p) b (Display.fst b p) (projectionFull b p h)
    (projectionEmbedding 0 0 b p c) (projectionPoints b p t)
def complete (b p : Expr) := invertible (Display.total b p) b (Display.fst b p)
def read (j : Nat) (b p e : Expr) := Expr.bind .lam b
  (Display.get j (b.wk 0) (p.wk 0) (.var 0) (chosen (e.wk 0) (.var 0)))
def continueWith (j : Nat) (b p : Expr) :=
  Expr.bind .lam (complete b p) (read j (b.wk 0) (p.wk 0) (.var 0))

theorem sub_projectionTest (s : Sub) (n : Nat) (b p : Expr) :
    sub s (projectionTest n b p) = projectionTest n (sub s b) (sub s p) := by
  simp only [projectionTest,sub_test,Display.sub_total,Display.sub_fst]

theorem sub_complete (s : Sub) (b p : Expr) :
    sub s (complete b p) = complete (sub s b) (sub s p) := by
  simp only [complete,sub_invertible,Display.sub_total,Display.sub_fst]

theorem sub_continueWith (s : Sub) (j : Nat) (b p : Expr) :
    sub s (continueWith j b p) = continueWith j (sub s b) (sub s p) := by
  simp only [continueWith,sub,sub_complete,read,Display.sub_get,chosen,sub_wk]; rfl

section
variable (hb : Judges Γ b (.univ i)) (hp : Judges Γ p (b.fn (.univ j)))
include hb hp

theorem completeTyped : Judges Γ (complete b p) (.univ (max i j)) := by
  have t := invertibleTyped (Display.totalTyped hb hp) hb (Display.fstTyped hb hp)
  simp only [Nat.max_eq_left (Nat.le_max_left i j), Nat.max_eq_right (Nat.le_max_left i j)] at t
  exact t

theorem readTyped (he : Judges Γ e (complete b p)) :
    Judges Γ (read j b p e) (Ext.pi b p) := by
  have k := wkInvertible he b
  rw [Display.wk_total,Display.wk_fst] at k
  exact .lam hb (Display.getTyped (hb.wk b) (hp.wkFn b)
    .here (.fst (contracts k (Judges.here (a:=b)))))

theorem continueWithTyped :
    Judges Γ (continueWith j b p) ((complete b p).fn (Ext.pi b p)) := by
  let w := complete b p
  have k := Judges.here (Γ:=Γ) (a:=complete b p)
  rw [wk_subst (complete _ _),sub_complete,← wk_subst,← wk_subst] at k
  rw [Expr.fn,wk_subst (Ext.pi _ _),Ext.sub_pi,← wk_subst,← wk_subst]
  exact .lam (completeTyped hb hp) (readTyped (hb.wk w) (hp.wkFn w) k)

end

section
variable (hb : Judges (Γ.lock flat) b (.univ 0)) (hp : Judges (Γ.lock flat) p (b.fn (.univ 0)))
    (hh : Judges (Γ.lock flat) h (closed b p)) (hc : Judges (Γ.lock flat) c (Test.pointwise b p))
    (ht : Judges (Γ.lock flat) t (support b p))
include hb hp hh hc ht

theorem projectionTestsTyped (n : Nat) :
    Judges Γ (projectionTests n b p h c t) (projectionTest n b p) :=
  testsTyped (Display.totalTyped hb hp) hb (Display.fstTyped hb hp)
    (projectionFullTyped hb hp hh) (projectionEmbeddingTyped hb hp hc)
    (projectionPointsTyped hb.again hp.again ht) n

theorem reduction :
    (∀ n, Judges Γ (projectionTests n b p h c t) (projectionTest n b p)) ∧
    Judges Γ (continueWith 0 b p) ((complete b p).fn (Ext.pi b p)) :=
  ⟨projectionTestsTyped hb hp hh hc ht, continueWithTyped hb.fromLock hp.fromLock⟩

theorem fromSeparation {R : Env → Expr → Prop} (sep : Separates R)
    (use : ∀ {Γ : Env} {a b f : Expr}, Judges Γ f (a.fn b) → R Γ a → R Γ b) :
    R Γ (Ext.pi b p) :=
  use (continueWithTyped hb.fromLock hp.fromLock)
    (sep (Display.totalTyped hb hp) hb (Display.fstTyped hb hp)
      (fun n => ⟨_, projectionTestsTyped hb hp hh hc ht n⟩))

end
end RSTT.FlatParameters.Detection
