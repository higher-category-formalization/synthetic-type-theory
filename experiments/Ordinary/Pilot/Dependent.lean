import Pilot.Congruence

/-!
The public forms of the congruence rules infer the redundant formation
and fiber comparison premises of the primitive rules.
-/
open RSTT RSTT.Simplicial
namespace Pilot

variable {n m k l : Nat} {B U : Base n} {Γ : Ctx n m} {Θ : Ctx n l} {Ω : Ctx n k}
  {σ τ : Sub n m l} {μ ν : Sub n l k} {A C : Ty n m} {a b : Tm n m}
  {P Q : Ty n (m+1)}

def D.typeCongr (d : D B Γ (.ty A)) (h : Related B Γ U Θ σ τ) :
    D U Θ (.te (A.sub σ) (A.sub τ)) := d.natural.compare h

def D.termCongr (d : D B Γ (.tm a A)) (h : Related B Γ U Θ σ τ) :
    D U Θ (.eq (a.sub σ) (a.sub τ) (A.sub σ)) := d.natural.2 h

def D.appCongr {f g : Tm n m} (u : D B Γ (.eq f g (.pi A P)))
    (x : D B Γ (.eq a b A)) :
    D B Γ (.eq (.app f a) (.app g b) (P.sub (Sub.one a))) :=
  .appEq u x (u.regular.out.1.openPi.2.fiberEq x)

def D.pairCongr {a' b' : Tm n m} (p : D B (Γ.snoc A) (.ty P))
    (x : D B Γ (.eq a a' A)) (y : D B Γ (.eq b b' (P.sub (Sub.one a)))) :
    D B Γ (.eq (.pair a b) (.pair a' b') (.sigma A P)) :=
  .pairEq x.regular.out.1 p x y (p.fiberEq x)

def D.sndCongr (e : D B Γ (.eq a b (.sigma A P))) :
    D B Γ (.eq (.snd a) (.snd b) (P.sub (Sub.one (.fst a)))) :=
  .sndEq e (e.regular.out.1.openSigma.2.fiberEq (.fstEq e))

def D.piCongr (e : D B Γ (.te A C)) (f : D B (Γ.snoc A) (.te P Q)) :
    D B Γ (.te (.pi A P) (.pi C Q)) := .piEq e.regular.out.1 e f

def D.sigmaCongr (e : D B Γ (.te A C)) (f : D B (Γ.snoc A) (.te P Q)) :
    D B Γ (.te (.sigma A P) (.sigma C Q)) := .sigmaEq e.regular.out.1 e f

end Pilot
