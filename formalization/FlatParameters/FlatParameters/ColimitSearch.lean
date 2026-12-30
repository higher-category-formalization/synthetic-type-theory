import FlatParameters.Script

/-! Search for formation and injections at arbitrary universe levels.
All successes produce uniform typing derivations. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace Every
variable {Γ : Env} {a b c f g : Expr} {i j k : Nat}
theorem sum (h : Every Γ a (.univ i)) (e : Every Γ b (.univ j)) :
    Every Γ (.two .sum a b) (.univ (max i j)) := by
  intro l Δ r
  rw [shift, show l + max i j = max (l+i) (l+j) by omega]
  exact .sum (h r) (e r)

theorem trunc (h : Every Γ a (.univ i)) : Every Γ (.one .trunc a) (.univ i) :=
  fun _ _ r => .trunc (h r)

theorem po (ha : Every Γ a (.univ i)) (hb : Every Γ b (.univ j))
    (hc : Every Γ c (.univ k)) (hf : Every Γ f (a.fn b)) (hg : Every Γ g (a.fn c)) :
    Every Γ (.two .pushout f g) (.univ (max i (max j k))) := by
  intro l Δ r
  rw [shift, show l + max i (max j k) = max (l+i) (max (l+j) (l+k)) by omega]
  have u := hf r
  have v := hg r
  rw [shift_fn] at u v
  exact .pushout (ha r) (hb r) (hc r) u v

theorem inL (hp : Every Γ (.two .pushout f g) (.univ i))
    (hf : Every Γ f (a.fn b)) (hg : Every Γ g (a.fn c)) :
    Every Γ (.two .left f g) (b.fn (.two .pushout f g)) := by
  intro l Δ r
  have u := hf r
  have v := hg r
  rw [shift_fn] at u v ⊢
  exact .left (hp r) u v

theorem inR (hp : Every Γ (.two .pushout f g) (.univ i))
    (hf : Every Γ f (a.fn b)) (hg : Every Γ g (a.fn c)) :
    Every Γ (.two .right f g) (c.fn (.two .pushout f g)) := by
  intro l Δ r
  have u := hf r
  have v := hg r
  rw [shift_fn] at u v ⊢
  exact .right (hp r) u v
end Every

def spanOp (f : Engine) (s : Scope) (o : Binary) (x y : Code) : Answer s (.two o x y) := do
  let some ⟨.bind .pi a p,h⟩ := f s x | none
  let some ⟨.bind .pi d q,k⟩ := f s y | none
  let b := Expr.subst 0 (.basic .star) p
  let c := Expr.subst 0 (.basic .star) q
  if e : p = b.wk 0 ∧ q = c.wk 0 ∧ d = a then
    let some ⟨_,ha⟩ := sortOf f s a | none
    let some ⟨_,hb⟩ := sortOf f s b | none
    let some ⟨_,hc⟩ := sortOf f s c | none
    have l : Every s.env x.raw (a.fn b) := by rw [Expr.fn,← e.1]; exact h
    have r : Every s.env y.raw (a.fn c) := by rw [Expr.fn,← e.2.1,← e.2.2]; exact k
    have t := Every.po ha hb hc l r
    let out : Answer s (.two o x y) :=
      match o with
      | .pushout => some ⟨_,t⟩
      | .left => some ⟨_,.inL t l r⟩
      | .right => some ⟨_,.inR t l r⟩
      | _ => none
    out
  else none

def enriched (f : Engine) (s : Scope) (t : Code) : Answer s t :=
  match t with
  | .one .trunc x => do
    let some ⟨_,h⟩ := levelOf f s x | none
    return ⟨_,.trunc h⟩
  | .two .sum x y => do
    let some ⟨_,h⟩ := levelOf f s x | none
    let some ⟨_,k⟩ := levelOf f s y | none
    return ⟨_,.sum h k⟩
  | .two .pushout x y => spanOp f s .pushout x y
  | .two .left x y => spanOp f s .left x y
  | .two .right x y => spanOp f s .right x y
  | u => step f s u

def colimits : Nat → Engine
| 0 => fun _ _ => none
| n+1 => enriched (colimits n)

def accepts (t a : Expr) : Bool := (check (colimits 100) .empty (embed t) a).isSome

theorem validate {t a : Expr} (h : accepts t a) : Every .empty t a := by
  have k := ((check (colimits 100) .empty (embed t) a).get h).down
  rw [raw_embed] at k
  exact k

end RSTT.FlatParameters.Derivation
