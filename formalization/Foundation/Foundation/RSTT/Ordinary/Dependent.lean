import Foundation.RSTT.Ordinary.Congruence

/-!
The public forms of the congruence rules infer the redundant formation
and fiber comparison premises of the primitive rules.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S}

variable {n m k l : Nat} {B U : Base T n} {Γ : Ctx S n m} {Θ : Ctx S n l} {Ω : Ctx S n k}
  {σ τ : TSub S n m l} {μ ν : TSub S n l k} {A C : Ty S n m} {a b : Tm S n m}
  {P Q : Ty S n (m+1)}

def Derivation.typeCongr (d : Derivation B Γ (.ty A)) (h : Related B Γ U Θ σ τ) :
    Derivation U Θ (.te (A.sub σ) (A.sub τ)) := d.natural.compare h

def Derivation.termCongr (d : Derivation B Γ (.tm a A)) (h : Related B Γ U Θ σ τ) :
    Derivation U Θ (.eq (a.sub σ) (a.sub τ) (A.sub σ)) := d.natural.2 h

def Derivation.appCongr {f g : Tm S n m} (u : Derivation B Γ (.eq f g (.pi A P)))
    (x : Derivation B Γ (.eq a b A)) :
    Derivation B Γ (.eq (.app f a) (.app g b) (P.sub (TSub.one a))) :=
  .appEq u x (u.regular.out.1.openPi.2.fiberEq x)

def Derivation.pairCongr {a' b' : Tm S n m} (p : Derivation B (Γ.snoc A) (.ty P))
    (x : Derivation B Γ (.eq a a' A)) (y : Derivation B Γ (.eq b b' (P.sub (TSub.one a)))) :
    Derivation B Γ (.eq (.pair a b) (.pair a' b') (.sigma A P)) :=
  .pairEq x.regular.out.1 p x y (p.fiberEq x)

def Derivation.sndCongr (e : Derivation B Γ (.eq a b (.sigma A P))) :
    Derivation B Γ (.eq (.snd a) (.snd b) (P.sub (TSub.one (.fst a)))) :=
  .sndEq e (e.regular.out.1.openSigma.2.fiberEq (.fstEq e))

def Derivation.piCongr (e : Derivation B Γ (.te A C)) (f : Derivation B (Γ.snoc A) (.te P Q)) :
    Derivation B Γ (.te (.pi A P) (.pi C Q)) := .piEq e.regular.out.1 e f

def Derivation.sigmaCongr (e : Derivation B Γ (.te A C)) (f : Derivation B (Γ.snoc A) (.te P Q)) :
    Derivation B Γ (.te (.sigma A P) (.sigma C Q)) := .sigmaEq e.regular.out.1 e f

end RSTT.Ordinary
