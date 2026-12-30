import LICSModes.Contexts

/-!
Judgments relative to typed de Bruijn declarations. A standalone
judgment in context requires Valid Γ. The local rules expose each lock.
The two branches of modal elimination use distinct telescopes. Path
induction binds y and p in the motive. The last five constructors
present the path comparison of LICS §2.2, Axiom 3. Its inverse laws are
terms of identity types, with computation for the forward map at refl.
-/
namespace RSTT.LICS
open Mode

inductive Judg (n : Nat) where
  | ty (A : Expr n)
  | tm (t A : Expr n)
  | teq (A B : Expr n)
  | eq (t u A : Expr n)

def Judg.ren (r : Ren m n) : Judg m → Judg n
  | .ty A => .ty (A.ren r)
  | .tm t A => .tm (t.ren r) (A.ren r)
  | .teq A B => .teq (A.ren r) (B.ren r)
  | .eq t u A => .eq (t.ren r) (u.ren r) (A.ren r)

def Judg.sub (s : Subst m n) : Judg m → Judg n
  | .ty A => .ty (A.sub s)
  | .tm t A => .tm (t.sub s) (A.sub s)
  | .teq A B => .teq (A.sub s) (B.sub s)
  | .eq t u A => .eq (t.sub s) (u.sub s) (A.sub s)

inductive Derives : {n : Nat} → Ctx n → Judg n → Prop where
  | var {Γ : Ctx n} :
      Γ.use i plain →
      Derives Γ (.tm (.var i) (Γ.type i))
  | one {Γ : Ctx n} :
      Derives Γ (.ty .one)
  | star {Γ : Ctx n} :
      Derives Γ (.tm .star .one)
  | bit {Γ : Ctx n} :
      Derives Γ (.ty .bit)
  | lit {Γ : Ctx n} :
      Derives Γ (.tm (.lit b) .bit)
  | cond {Γ : Ctx n} :
      Derives (Γ.snoc plain .bit) (.ty B) →
      Derives Γ (.tm t (B.sub (single (.lit true)))) →
      Derives Γ (.tm u (B.sub (single (.lit false)))) →
      Derives Γ (.tm x .bit) →
      Derives Γ (.tm (.cond B x t u) (B.sub (single x)))
  | sigma {Γ : Ctx n} :
      Derives Γ (.ty A) →
      Derives (Γ.snoc plain A) (.ty B) →
      Derives Γ (.ty (.sigma A B))
  | pair {Γ : Ctx n} :
      Derives Γ (.ty A) →
      Derives (Γ.snoc plain A) (.ty B) →
      Derives Γ (.tm x A) →
      Derives Γ (.tm y (B.sub (single x))) →
      Derives Γ (.tm (.pair x y) (.sigma A B))
  | fst {Γ : Ctx n} :
      Derives Γ (.tm p (.sigma A B)) →
      Derives Γ (.tm (.fst p) A)
  | snd {Γ : Ctx n} :
      Derives Γ (.tm p (.sigma A B)) →
      Derives Γ (.tm (.snd p) (B.sub (single (.fst p))))
  | path {Γ : Ctx n} :
      Derives Γ (.ty A) →
      Derives Γ (.tm x A) →
      Derives Γ (.tm y A) →
      Derives Γ (.ty (.path A x y))
  | refl {Γ : Ctx n} :
      Derives Γ (.ty A) →
      Derives Γ (.tm x A) →
      Derives Γ (.tm (.refl x) (.path A x x))
  | ind {Γ : Ctx n} :
      Derives Γ (.ty A) →
      Derives Γ (.tm x A) →
      Derives (Γ.paths A x) (.ty B) →
      Derives Γ (.tm d (B.sub (double x (.refl x)))) →
      Derives Γ (.tm y A) →
      Derives Γ (.tm p (.path A x y)) →
      Derives Γ (.tm (.ind B d y p) (B.sub (double y p)))
  | pi {Γ : Ctx n} :
      Derives (Γ.lock μ) (.ty A) →
      Derives (Γ.snoc μ A) (.ty B) →
      Derives Γ (.ty (.pi μ A B))
  | lam {Γ : Ctx n} :
      Derives (Γ.lock μ) (.ty A) →
      Derives (Γ.snoc μ A) (.ty B) →
      Derives (Γ.snoc μ A) (.tm t B) →
      Derives Γ (.tm (.lam μ A t) (.pi μ A B))
  | ap {Γ : Ctx n} :
      Derives Γ (.tm f (.pi μ A B)) →
      Derives (Γ.lock μ) (.tm x A) →
      Derives Γ (.tm (.ap μ f x) (B.sub (single x)))
  | box {Γ : Ctx n} :
      Derives (Γ.lock μ) (.ty A) →
      Derives Γ (.ty (.box μ A))
  | intro {Γ : Ctx n} :
      Derives (Γ.lock μ) (.tm x A) →
      Derives Γ (.tm (.intro μ x) (.box μ A))
  | letMod {Γ : Ctx n} :
      Derives (Γ.lock (ν ⋆ μ)) (.ty A) →
      Derives (Γ.snoc ν (.box μ A)) (.ty B) →
      Derives (Γ.snoc (ν ⋆ μ) A) (.tm v (B.sub (branch μ))) →
      Derives (Γ.lock ν) (.tm u (.box μ A)) →
      Derives Γ (.tm (.letMod ν μ B u v) (B.sub (single u)))
  | eqRefl {Γ : Ctx n} :
      Derives Γ (.tm x A) →
      Derives Γ (.eq x x A)
  | eqSymm {Γ : Ctx n} :
      Derives Γ (.eq x y A) →
      Derives Γ (.eq y x A)
  | eqTrans {Γ : Ctx n} :
      Derives Γ (.eq x y A) →
      Derives Γ (.eq y z A) →
      Derives Γ (.eq x z A)
  | tyRefl {Γ : Ctx n} :
      Derives Γ (.ty A) →
      Derives Γ (.teq A A)
  | tySymm {Γ : Ctx n} :
      Derives Γ (.teq A B) →
      Derives Γ (.teq B A)
  | tyTrans {Γ : Ctx n} :
      Derives Γ (.teq A B) →
      Derives Γ (.teq B C) →
      Derives Γ (.teq A C)
  | conv {Γ : Ctx n} :
      Derives Γ (.tm x A) →
      Derives Γ (.teq A B) →
      Derives Γ (.tm x B)
  | eqConv {Γ : Ctx n} :
      Derives Γ (.eq x y A) →
      Derives Γ (.teq A B) →
      Derives Γ (.eq x y B)
  | tyCong {Γ : Ctx n} :
      Derives (Γ.lock μ) (.eq x y A) →
      Derives (Γ.snoc μ A) (.ty B) →
      Derives Γ (.teq (B.sub (single x)) (B.sub (single y)))
  | congr {Γ : Ctx n} :
      Derives (Γ.lock μ) (.eq x y A) →
      Derives (Γ.snoc μ A) (.tm t B) →
      Derives Γ (.eq (t.sub (single x)) (t.sub (single y)) (B.sub (single x)))
  | piCong {Γ : Ctx n} :
      Derives (Γ.lock μ) (.teq A C) →
      Derives (Γ.snoc μ A) (.teq B D) →
      Derives (Γ.snoc μ C) (.ty D) →
      Derives Γ (.teq (.pi μ A B) (.pi μ C D))
  | sigmaCong {Γ : Ctx n} :
      Derives Γ (.teq A C) →
      Derives (Γ.snoc plain A) (.teq B D) →
      Derives (Γ.snoc plain C) (.ty D) →
      Derives Γ (.teq (.sigma A B) (.sigma C D))
  | boxCong {Γ : Ctx n} :
      Derives (Γ.lock μ) (.teq A B) →
      Derives Γ (.teq (.box μ A) (.box μ B))
  | lamCong {Γ : Ctx n} :
      Derives (Γ.lock μ) (.ty A) →
      Derives (Γ.snoc μ A) (.ty B) →
      Derives (Γ.snoc μ A) (.eq t u B) →
      Derives Γ (.eq (.lam μ A t) (.lam μ A u) (.pi μ A B))
  | beta {Γ : Ctx n} :
      Derives (Γ.lock μ) (.ty A) →
      Derives (Γ.snoc μ A) (.ty B) →
      Derives (Γ.snoc μ A) (.tm t B) →
      Derives (Γ.lock μ) (.tm x A) →
      Derives Γ (.eq (.ap μ (.lam μ A t) x) (t.sub (single x)) (B.sub (single x)))
  | eta {Γ : Ctx n} :
      Derives (Γ.lock μ) (.ty A) →
      Derives (Γ.snoc μ A) (.ty B) →
      Derives Γ (.tm f (.pi μ A B)) →
      Derives Γ (.eq (.lam μ A (.ap μ (f.ren Fin.succ) (.var 0))) f (.pi μ A B))
  | letBeta {Γ : Ctx n} :
      Derives (Γ.lock (ν ⋆ μ)) (.ty A) →
      Derives (Γ.snoc ν (.box μ A)) (.ty B) →
      Derives (Γ.snoc (ν ⋆ μ) A) (.tm v (B.sub (branch μ))) →
      Derives (Γ.lock (ν ⋆ μ)) (.tm x A) →
      Derives Γ (.eq (.letMod ν μ B (.intro μ x) v) (v.sub (single x)) (B.sub (single (.intro μ x))))
  | indBeta {Γ : Ctx n} :
      Derives Γ (.ty A) →
      Derives Γ (.tm x A) →
      Derives (Γ.paths A x) (.ty B) →
      Derives Γ (.tm d (B.sub (double x (.refl x)))) →
      Derives Γ (.eq (.ind B d x (.refl x)) d (B.sub (double x (.refl x))))
  | fstBeta {Γ : Ctx n} :
      Derives Γ (.ty A) →
      Derives (Γ.snoc plain A) (.ty B) →
      Derives Γ (.tm x A) →
      Derives Γ (.tm y (B.sub (single x))) →
      Derives Γ (.eq (.fst (.pair x y)) x A)
  | sndBeta {Γ : Ctx n} :
      Derives Γ (.ty A) →
      Derives (Γ.snoc plain A) (.ty B) →
      Derives Γ (.tm x A) →
      Derives Γ (.tm y (B.sub (single x))) →
      Derives Γ (.eq (.snd (.pair x y)) y (B.sub (single x)))
  | pairEta {Γ : Ctx n} :
      Derives Γ (.tm z (.sigma A B)) →
      Derives Γ (.eq (.pair (.fst z) (.snd z)) z (.sigma A B))
  | condTrue {Γ : Ctx n} :
      Derives (Γ.snoc plain .bit) (.ty B) →
      Derives Γ (.tm t (B.sub (single (.lit true)))) →
      Derives Γ (.tm u (B.sub (single (.lit false)))) →
      Derives Γ (.eq (.cond B (.lit true) t u) t (B.sub (single (.lit true))))
  | condFalse {Γ : Ctx n} :
      Derives (Γ.snoc plain .bit) (.ty B) →
      Derives Γ (.tm t (B.sub (single (.lit true)))) →
      Derives Γ (.tm u (B.sub (single (.lit false)))) →
      Derives Γ (.eq (.cond B (.lit false) t u) u (B.sub (single (.lit false))))
  | modPath {Γ : Ctx n} :
      Derives (Γ.lock μ) (.ty A) →
      Derives (Γ.lock μ) (.tm x A) →
      Derives (Γ.lock μ) (.tm y A) →
      Derives Γ (.tm p (.path (.box μ A) (.intro μ x) (.intro μ y))) →
      Derives Γ (.tm (.modPath μ p) (.box μ (.path A x y)))
  | unmodPath {Γ : Ctx n} :
      Derives (Γ.lock μ) (.ty A) →
      Derives (Γ.lock μ) (.tm x A) →
      Derives (Γ.lock μ) (.tm y A) →
      Derives Γ (.tm p (.box μ (.path A x y))) →
      Derives Γ (.tm (.unmodPath μ p) (.path (.box μ A) (.intro μ x) (.intro μ y)))
  | sect {Γ : Ctx n} :
      Derives (Γ.lock μ) (.ty A) →
      Derives (Γ.lock μ) (.tm x A) →
      Derives (Γ.lock μ) (.tm y A) →
      Derives Γ (.tm p (.path (.box μ A) (.intro μ x) (.intro μ y))) →
      Derives Γ (.tm (.sect μ p) (.path (.path (.box μ A) (.intro μ x) (.intro μ y)) (.unmodPath μ (.modPath μ p)) p))
  | retr {Γ : Ctx n} :
      Derives (Γ.lock μ) (.ty A) →
      Derives (Γ.lock μ) (.tm x A) →
      Derives (Γ.lock μ) (.tm y A) →
      Derives Γ (.tm p (.box μ (.path A x y))) →
      Derives Γ (.tm (.retr μ p) (.path (.box μ (.path A x y)) (.modPath μ (.unmodPath μ p)) p))
  | modBeta {Γ : Ctx n} :
      Derives (Γ.lock μ) (.ty A) →
      Derives (Γ.lock μ) (.tm x A) →
      Derives Γ (.eq (.modPath μ (.refl (.intro μ x))) (.intro μ (.refl x)) (.box μ (.path A x x)))

inductive Valid : {n : Nat} → Ctx n → Prop where
  | empty : Valid .empty
  | lock {Γ : Ctx n} : Valid Γ → (μ : Mode) → Valid (Γ.lock μ)
  | snoc {Γ : Ctx n} : Valid Γ → Derives (Γ.lock μ) (.ty A) → Valid (Γ.snoc μ A)

end RSTT.LICS
