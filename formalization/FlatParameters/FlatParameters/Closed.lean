import FlatParameters.Structural

/-! Preservation of every rule of the original closed-parameter
fragment, including the precise raw type of its tiny witness. -/
namespace RSTT.FlatParameters
open TT LICS.Mode

theorem closed_action {a b : Expr} (ha : Expr.inScope 0 a) (hb : Expr.inScope 0 b) :
    action a b = TT.forward a b := by
  simp only [action, underlying, powMap, Expr.power, Expr.fn, Expr.wk,
    Expr.constant_wk ha, Expr.constant_wk hb]
  rfl

theorem closed_type {a b : Expr} {i j} (ha : Has [] a (.univ i)) (hb : Has [] b (.univ j)) :
    axiom8 a b = TT.ax8 (fixed a) (fixed b) 0 := by
  have s : source a b = TT.src a b := by
    simp only [source, Expr.fn, Expr.wk, Expr.constant_wk ha.scope]; rfl
  have t : target a b = TT.dst a b := by
    simp only [target, Expr.power, Expr.fn, Expr.constant_wk ha.scope, Expr.constant_wk hb.scope]; rfl
  have k := Expr.constant_wk (TT.source ha hb).scope
  have l := Expr.constant_wk (TT.act ha hb).scope
  rw [axiom8,s,t,closed_action ha.scope hb.scope]
  simp only [invertible, fiber, contraction, Expr.wk, TT.src, TT.forward, k, l]
  rfl

def Extends (Γ : Env) (g : TT.Context) :=
  ∀ {i a}, lookup g i = some a → Γ.Entry i plain a

theorem Extends.empty {Γ : Env} : Extends Γ [] := by
  intro i a h; cases h

theorem Extends.bind {Γ : Env} {g : TT.Context} (h : Extends Γ g) (a : Expr) :
    Extends (Γ.bind a) (a :: g) := by
  intro i b p
  cases i with
  | zero => exact Env.entry_zero.mpr ⟨Option.some.inj p,LICS.Mode.refl _⟩
  | succ =>
    simp only [lookup, Option.map_eq_some_iff] at p
    obtain ⟨_,u,rfl⟩ := p
    exact Env.entry_succ.mpr ⟨_,h u,rfl⟩

theorem ofOld {g : TT.Context} {x a : Expr} (d : Has g x a) {Γ : Env} (e : Extends Γ g) :
    Judges Γ x a := by
  induction d generalizing Γ with
  | var h => exact .var (e h)
  | typeU => exact .typeU _
  | basic => exact .basic _
  | pi _ _ i j => exact .pi (i e) (j (e.bind _))
  | sigma _ _ i j => exact .sigma (i e) (j (e.bind _))
  | lam _ _ i j => exact .lam (i e) (j (e.bind _))
  | app _ _ i j => exact .app (i e) (j e)
  | ap _ _ _ _ i j k l => exact .ap (i e) (j e) (k e) (l e)
  | expand _ _ i j => exact .expand (i e) (j e)
  | pack _ _ _ i j k => exact .pack (i e) (j e) (k e)
  | fst _ i => exact .fst (i e)
  | snd _ i => exact .snd (i e)
  | ident _ _ _ i j k => exact .ident (i e) (j e) (k e)
  | refl _ i => exact .refl (i e)
  | sum _ _ i j => exact .sum (i e) (j e)
  | trunc _ i => exact .trunc (i e)
  | pushout _ _ _ _ _ i j k l m => exact .pushout (i e) (j e) (k e) (l e) (m e)
  | left _ _ _ i j k => exact .left (i e) (j e) (k e)
  | right _ _ _ i j k => exact .right (i e) (j e) (k e)
  | flat _ i => exact .flat (i Extends.empty)
  | introFlat _ i => exact .introFlat (i Extends.empty)
  | out _ i => exact .out (i e)
  | mapFlat _ i => exact .mapFlat (i Extends.empty)
  | reprT _ i => exact .reprT (i Extends.empty)
  | eps _ i => exact .eps (i Extends.empty)
  | tiny p q i j =>
    rw [← closed_type p q]
    exact .tiny (i Extends.empty) (j Extends.empty)

theorem closed {x a : Expr} (h : Has [] x a) (Γ : Env) : Judges Γ x a :=
  ofOld h Extends.empty

def ordinary : TT.Context → Env
  | [] => .empty
  | a :: g => (ordinary g).bind a

theorem preserve {g : TT.Context} {x a : Expr} (h : Has g x a) :
    Judges (ordinary g) x a := by
  refine ofOld h ?_
  clear h
  induction g with
  | nil => exact Extends.empty
  | cons a _ ih => exact ih.bind a

end RSTT.FlatParameters
