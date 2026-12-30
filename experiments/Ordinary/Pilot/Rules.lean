import Pilot.Suffix
/-!
RS v5 §2.1, pp. 9–10. Ctx formation, type formation, typing, type equality
and term equality share one inductive family. The tope component uses the
actual strict interval theory. The fragment includes unit and identity
formation/introduction, Π, Σ with projections, conversion and Figure 3.
Binder congruence compares codomains over the left domain. Term
congruence for different fibers records the required conversion.
-/
open RSTT RSTT.Simplicial
namespace Pilot

structure Base (n : Nat) where
  cube : CubeCtx sig n
  faces : TopeCtx sig n

variable {n k m l : Nat}

def Base.add (B : Base n) (p : Tope sig n) : Base n := ⟨B.cube, p :: B.faces⟩
def Base.up (B : Base n) (I : Cube sig) : Base (n+1) :=
  ⟨B.cube.push I, TopeCtx.subst .weaken B.faces⟩
abbrev Holds (B : Base n) (p : Tope sig n) := Entails theory B.cube B.faces p

inductive J (n m : Nat) where
  | ctx
  | ty (A : Ty n m)
  | tm (a : Tm n m) (A : Ty n m)
  | te (A C : Ty n m)
  | eq (a b : Tm n m) (A : Ty n m)

def J.ps (ρ : Points n k) : J n m → J k m
  | .ctx => .ctx
  | .ty A => .ty (A.ps ρ)
  | .tm a A => .tm (a.ps ρ) (A.ps ρ)
  | .te A C => .te (A.ps ρ) (C.ps ρ)
  | .eq a b A => .eq (a.ps ρ) (b.ps ρ) (A.ps ρ)

def J.sub (σ : Sub n m l) : J n m → J n l
  | .ctx => .ctx
  | .ty A => .ty (A.sub σ)
  | .tm a A => .tm (a.sub σ) (A.sub σ)
  | .te A C => .te (A.sub σ) (C.sub σ)
  | .eq a b A => .eq (a.sub σ) (b.sub σ) (A.sub σ)

inductive D : {n m : Nat} → Base n → Ctx n m → J n m → Type where
  | nil : WF B.cube B.faces → D B .nil .ctx
  | snoc : D B Γ .ctx → D B Γ (.ty A) → D B (Γ.snoc A) .ctx
  | unitF : D B Γ .ctx → D B Γ (.ty .unit)
  | pathF : D B Γ (.ty A) → D B Γ (.tm a A) → D B Γ (.tm b A) →
      D B Γ (.ty (.path A a b))
  | piF : D B Γ (.ty A) → D B (Γ.snoc A) (.ty P) → D B Γ (.ty (.pi A P))
  | sigmaF : D B Γ (.ty A) → D B (Γ.snoc A) (.ty P) → D B Γ (.ty (.sigma A P))
  | var {n m : Nat} {B : Base n} {Γ : Ctx n m} : D B Γ .ctx → (i : Fin m) → D B Γ (.tm (.var i) (Γ.lookup i))
  | unit : D B Γ .ctx → D B Γ (.tm .unit .unit)
  | introId : D B Γ (.tm a A) → D B Γ (.tm (.refl a) (.path A a a))
  | lam : D B Γ (.ty A) → D B (Γ.snoc A) (.tm b P) → D B Γ (.tm (.lam b) (.pi A P))
  /-- No premise for the formation of the result type. -/
  | app : D B Γ (.tm f (.pi A P)) → D B Γ (.tm a A) →
      D B Γ (.tm (.app f a) (P.sub (Sub.one a)))
  | pair : D B Γ (.ty A) → D B (Γ.snoc A) (.ty P) →
      D B Γ (.tm a A) → D B Γ (.tm b (P.sub (Sub.one a))) →
      D B Γ (.tm (.pair a b) (.sigma A P))
  | fst : D B Γ (.tm w (.sigma A P)) → D B Γ (.tm (.fst w) A)
  | snd : D B Γ (.tm w (.sigma A P)) →
      D B Γ (.tm (.snd w) (P.sub (Sub.one (.fst w))))
  | conv : D B Γ (.tm a A) → D B Γ (.te A C) → D B Γ (.tm a C)
  | tyRefl : D B Γ (.ty A) → D B Γ (.te A A)
  | tySym : D B Γ (.te A C) → D B Γ (.te C A)
  | tyTrans : D B Γ (.te A C) → D B Γ (.te C E) → D B Γ (.te A E)
  | pathEq : D B Γ (.te A C) → D B Γ (.eq a a' A) → D B Γ (.eq b b' A) →
      D B Γ (.te (.path A a b) (.path C a' b'))
  /-- The left domain formation makes the binder available before regularity. -/
  | piEq : D B Γ (.ty A) → D B Γ (.te A C) → D B (Γ.snoc A) (.te P Q) →
      D B Γ (.te (.pi A P) (.pi C Q))
  | sigmaEq : D B Γ (.ty A) → D B Γ (.te A C) → D B (Γ.snoc A) (.te P Q) →
      D B Γ (.te (.sigma A P) (.sigma C Q))
  | refl : D B Γ (.tm a A) → D B Γ (.eq a a A)
  | sym : D B Γ (.eq a b A) → D B Γ (.eq b a A)
  | trans : D B Γ (.eq a b A) → D B Γ (.eq b c A) → D B Γ (.eq a c A)
  | eqConv : D B Γ (.eq a b A) → D B Γ (.te A C) → D B Γ (.eq a b C)
  | reflEq : D B Γ (.eq a b A) →
      D B Γ (.eq (.refl a) (.refl b) (.path A a a))
  | lamEq : D B Γ (.ty A) → D B (Γ.snoc A) (.eq b c P) →
      D B Γ (.eq (.lam b) (.lam c) (.pi A P))
  | appEq : D B Γ (.eq f g (.pi A P)) → D B Γ (.eq a b A) →
      D B Γ (.te (P.sub (Sub.one a)) (P.sub (Sub.one b))) →
      D B Γ (.eq (.app f a) (.app g b) (P.sub (Sub.one a)))
  | pairEq : D B Γ (.ty A) → D B (Γ.snoc A) (.ty P) →
      D B Γ (.eq a a' A) → D B Γ (.eq b b' (P.sub (Sub.one a))) →
      D B Γ (.te (P.sub (Sub.one a)) (P.sub (Sub.one a'))) →
      D B Γ (.eq (.pair a b) (.pair a' b') (.sigma A P))
  | fstEq : D B Γ (.eq w v (.sigma A P)) → D B Γ (.eq (.fst w) (.fst v) A)
  | sndEq : D B Γ (.eq w v (.sigma A P)) →
      D B Γ (.te (P.sub (Sub.one (.fst w))) (P.sub (Sub.one (.fst v)))) →
      D B Γ (.eq (.snd w) (.snd v) (P.sub (Sub.one (.fst w))))
  | piBeta : D B Γ (.ty A) → D B (Γ.snoc A) (.tm b P) → D B Γ (.tm a A) →
      D B Γ (.eq (.app (.lam b) a) (b.sub (Sub.one a)) (P.sub (Sub.one a)))
  | piEta : D B Γ (.tm f (.pi A P)) →
      D B Γ (.eq f (.lam (.app (f.sub Sub.shift) (.var 0))) (.pi A P))
  | fstBeta : D B Γ (.ty A) → D B (Γ.snoc A) (.ty P) →
      D B Γ (.tm a A) → D B Γ (.tm b (P.sub (Sub.one a))) →
      D B Γ (.eq (.fst (.pair a b)) a A)
  /-- The fiber comparison is needed to type the second projection at P[a]. -/
  | sndBeta : D B Γ (.ty A) → D B (Γ.snoc A) (.ty P) →
      D B Γ (.tm a A) → D B Γ (.tm b (P.sub (Sub.one a))) →
      D B Γ (.te (P.sub (Sub.one (.fst (.pair a b)))) (P.sub (Sub.one a))) →
      D B Γ (.eq (.snd (.pair a b)) b (P.sub (Sub.one a)))
  | sigmaEta : D B Γ (.tm w (.sigma A P)) →
      D B Γ (.eq w (.pair (.fst w) (.snd w)) (.sigma A P))
  | abort : Holds B .bot → D B Γ (.ty A) → D B Γ (.tm .abort A)
  | abortEq : Holds B .bot → D B Γ (.tm a A) → D B Γ (.eq a .abort A)
  | glue : Holds B (.disj p q) → D B Γ (.ty A) →
      D (B.add p) Γ (.tm a A) → D (B.add q) Γ (.tm b A) →
      D (B.add (.conj p q)) Γ (.eq a b A) → D B Γ (.tm (.glue p q a b) A)
  /-- Branch computation in any ambient context entailing the branch.
  The displayed forms in Figure 3 are recovered by weakening. -/
  | betaL : Holds B p → Holds B (.disj p q) → D B Γ (.ty A) →
      D (B.add p) Γ (.tm a A) → D (B.add q) Γ (.tm b A) →
      D (B.add (.conj p q)) Γ (.eq a b A) → D B Γ (.eq (.glue p q a b) a A)
  | betaR : Holds B q → Holds B (.disj p q) → D B Γ (.ty A) →
      D (B.add p) Γ (.tm a A) → D (B.add q) Γ (.tm b A) →
      D (B.add (.conj p q)) Γ (.eq a b A) → D B Γ (.eq (.glue p q a b) b A)
  | eta : Holds B (.disj p q) → D B Γ (.tm a A) → D B Γ (.eq a (.glue p q a a) A)
  /-- Explicit branch congruence, with both overlap proofs. -/
  | glueEq : Holds B (.disj p q) → D B Γ (.ty A) →
      D (B.add p) Γ (.eq a a' A) → D (B.add q) Γ (.eq b b' A) →
      D (B.add (.conj p q)) Γ (.eq a b A) → D (B.add (.conj p q)) Γ (.eq a' b' A) →
      D B Γ (.eq (.glue p q a b) (.glue p q a' b') A)
  /-- (2.2). Only the generic typing and the point premises are inputs. -/
  | point {n m : Nat} {B : Base n} {Γ : Ctx (n+1) m} {a : Tm (n+1) m} {A : Ty (n+1) m}
      {s t : Point sig n} {I : Cube sig} :
      Typed B.cube s I → Typed B.cube t I → Holds B (.eq s t) →
      D (B.up I) Γ (.tm a A) →
      D B (Γ.ps (.single s)) (.eq (a.ps (.single s)) (a.ps (.single t)) (A.ps (.single s)))
  /-- (*) with the same substitution on both sides, lifted through a suffix. -/
  | star : D B Γ (.tm a A) → Over (Γ.snoc A) Γ (Sub.one a) X Y f →
      D B X (.eq b c C) → D B Y (.eq (b.sub f) (c.sub f) (C.sub f))

end Pilot
