import TriangulatedSyntax.Closed

/-! The inverse direction of transposition is derived by elimination
of a contractible fiber. It is not a primitive term former. -/
namespace RSTT.TT
open Form
set_option maxRecDepth 4500
set_option maxHeartbeats 500000
abbrev fixed (a : Expr) : Form := fun _ => a

variable {a b f : Expr} {i j : Nat}

theorem mate_typed (ha : Has [] a (.univ i)) (hb : Has [] b (.univ j))
    (hf : Has [] f (Expr.fn b.power a)) :
    Has [] (mate (fixed a) (fixed b) (fixed f) 0) (Expr.fn b (.one .repr a)) := by
  have ea := Expr.constant_wk ha.scope
  have eb := Expr.constant_wk hb.scope
  have sa := Expr.constant_sub ha.scope
  have sb := Expr.constant_sub hb.scope
  simp only [Expr.fn,Expr.power,ea,eb] at hf
  have h := Has.app (Has.tiny ha hb (g:=[])) (Has.introFlat hf)
  simp only [Expr.fn,Expr.wk,ea]
  have r := Has.fst (Has.fst h)
  apply Has.out
  change Has [] _ (.one .flat (.bind .pi (Expr.subst 0 (.one .introFlat f) b)
    (.one .repr (Expr.subst 1 (Expr.wk 0 (.one .introFlat f)) a)))) at r
  rw [sa, sb] at r
  exact r

theorem triangle_typed (ha : Has [] a (.univ i)) (hb : Has [] b (.univ j))
    (hf : Has [] f (Expr.fn b.power a)) :
    Has [] (triangle (fixed a) (fixed b) (fixed f) 0)
      (eq (app (action (fixed a) (fixed b)) (fst (center (fixed a) (fixed b) (fixed f))))
        (box (fixed f)) 0) := by
  have ea := Expr.constant_wk ha.scope
  have eb := Expr.constant_wk hb.scope
  have ef := Expr.constant_wk hf.scope
  have sa := Expr.constant_sub ha.scope
  have sb := Expr.constant_sub hb.scope
  have sf := Expr.constant_sub hf.scope
  simp only [Expr.fn,Expr.power,ea,eb] at hf
  have h := Has.app (Has.tiny ha hb (g:=[])) (Has.introFlat hf)
  have r := Has.snd (Has.fst h)
  simp only [all,action,compose,mapI,app,binder,arr,pow,reprT,
    eps,binary,unary,lam,eq,free,I,constant,Expr.subst,Expr.wk,ea,eb,ef,sa,sb,sf,
    Nat.reduceAdd,Nat.reduceSub,beq_self_eq_true,ite_true] at r
  exact r

theorem lookup_append {g : Context} {n t} (h : lookup g n = some t) (d : Context) :
    lookup (g ++ d) n = some t := by
  induction g generalizing n t with
  | nil => cases h
  | cons a g ih =>
    cases n with
    | zero => exact h
    | succ n =>
      simp only [lookup,Option.map_eq_some_iff] at h
      obtain ⟨e,l,rfl⟩ := h
      simp only [List.cons_append,lookup,ih l,Option.map_some]

theorem Has.append {g x t} (h : Has g x t) (d : Context) : Has (g ++ d) x t := by
  induction h with
  | var h => exact .var (lookup_append h d)
  | typeU => exact .typeU _
  | basic _ e => exact .basic _ e
  | pi _ _ a b => exact .pi a b
  | sigma _ _ a b => exact .sigma a b
  | lam _ _ a b => exact .lam a b
  | app _ _ a b => exact .app a b
  | ap _ _ _ _ a b c e => exact .ap a b c e
  | expand _ _ a b => exact .expand a b
  | pack _ _ _ a b c => exact .pack a b c
  | fst _ h => exact .fst h
  | snd _ h => exact .snd h
  | ident _ _ _ a b c => exact .ident a b c
  | refl _ a => exact .refl a
  | sum _ _ a b => exact .sum a b
  | trunc _ a => exact .trunc a
  | pushout _ _ _ _ _ a b c e f => exact .pushout a b c e f
  | left _ _ _ a b c => exact .left a b c
  | right _ _ _ a b c => exact .right a b c
  | flat h _ => exact .flat h
  | introFlat h _ => exact .introFlat h
  | out _ h => exact .out h
  | mapFlat h _ => exact .mapFlat h
  | reprT h _ => exact .reprT h
  | eps h _ => exact .eps h
  | tiny h k _ _ => exact .tiny h k

theorem Has.closed {x t} (h : Has [] x t) {g : Context} : Has g x t :=
  h.append g

theorem Has.power (h : Has [] a (.univ i)) :
    Has [] a.power (.univ i) := by
  rw [Expr.power,Expr.fn,Expr.constant_wk h.scope]
  exact .pi (.basic .interval rfl) h.closed

theorem Has.identFn (h : Has [] a (.univ i)) :
    Has [] (.bind .lam a (.var 0)) (Expr.fn a a) :=
  .lam h (.var rfl)

theorem Has.applyClosed {g x} (h : Has g f (Expr.fn b a)) (hx : Has g x b)
    (ha : Has [] a (.univ i)) : Has g (.two .app f x) a := by
  have e := h.app hx
  simp only [Expr.constant_wk ha.scope,Expr.constant_sub ha.scope] at e
  exact e

theorem Has.unit (h : Has [] a (.univ i)) :
    Has [] (unitAt (fixed a) 0) (Expr.fn a (.one .repr a.power)) := by
  have k := mate_typed h.power h h.power.identFn
  rw [show unitAt (fixed a) 0 = mate (fixed a.power) (fixed a)
    (Form.lam (fixed a.power) id) 0 by
      simp only [Expr.power,Expr.fn,Expr.constant_wk h.scope];rfl]
  exact k

end RSTT.TT
