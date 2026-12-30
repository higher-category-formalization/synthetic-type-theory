import RezkComparison.Represented

/-! Package 10.11 with a single dependent product of equivalences.
Evaluation is the actual evaluation map of §9. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {P : Ty sig n (m+1)} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k e : Tm sig n m}

set_option maxRecDepth 4096
set_option maxHeartbeats 750000


namespace Represented

def equivalences (A D : Ty sig n m) :=
  Ty.sigma (A.arrow D) ((A.sub TSub.shift).isEquiv (D.sub TSub.shift) (.var 0))

def packed (A : Ty sig n m) (a b : Tm sig n m) :=
  Ty.pi A (equivalences (outgoing A a) (outgoing A b))

def forward (k : Tm sig n m) := Tm.lam k.expand.fst

theorem packed_sub (A : Ty sig n m) (a b : Tm sig n m) (σ : TSub sig n m l) :
    (packed A a b).sub σ = packed (A.sub σ) (a.sub σ) (b.sub σ) := by
  simp only [packed, Ty.sub, equivalences, Ty.arrow_sub, Ty.isEquiv_sub, Ty.shift_sub, outgoing_sub]
  rfl

theorem forward_sub (k : Tm sig n m) (σ : TSub sig n m l) :
    (forward k).sub σ = forward (k.sub σ) := by
  simp only [forward, Tm.sub, Tm.expand_sub]

def packedForm (X : HasType B Γ a A) (Y : HasType B Γ b A) : IsType B Γ (packed A a b) := by
  let t := (outForm X).arr (outForm Y)
  have r := t.newest
  rw [Ty.arrow_sub] at r
  exact .piF X.regular.out (.sigmaF t (r.isEquiv ((outForm Y).wk t)))

def forwardTyped (K : HasType B Γ k (packed A a b)) :
    HasType B Γ (forward k) (Yoneda.maps A a (outgoing A b)) :=
  .lam K.regular.out.openPi.1 (.fst K.expand)

def invert (X : HasType B Γ a A) (Y : HasType B Γ b A) (K : HasType B Γ k (packed A a b)) :
    Witness B Γ (fiberwise A a b (forward k)) := by
  have h := Derivation.snd K.expand
  rw [Ty.isEquiv_sub, Ty.drop_inst, Ty.drop_inst] at h
  let t := Derivation.fst K.expand
  exact (Witness.moveEquiv (outForm X) (outForm Y) t.expandLam.sym.toPath h.witness).lam

def evident (S : HasType B Γ c (isSegal A)) (X : HasType B Γ a A) (Y : HasType B Γ b A)
    (F : HasType B Γ f (Yoneda.maps A a (outgoing A b)))
    (K : HasType B Γ k (fiberwise A a b f)) :
    Witness B Γ (bi A c b a ((Yoneda.evid a).app f)) := by
  have h := Yoneda.evalBeta (outForm Y) X F
  rw [fiberAt, outgoing_inst] at h
  let t := (isosForm S Y X).openSigma.2
  have r := t.fiberEq h.sym
  simp only [bi_sub, Ty.drop_inst, Tm.drop_inst, Tm.sub] at r
  exact (theorem1011 S X Y F K).convert r

def result (S : HasType B Γ c (isSegal A)) (X : HasType B Γ a A) (Y : HasType B Γ b A)
    (K : HasType B Γ k (packed A a b)) :
    Witness B Γ (bi A c b a ((Yoneda.evid a).app (forward k))) :=
  evident S X Y (forwardTyped K) (invert X Y K).typed

def identify (R : HasType B Γ c (rezk A)) (X : HasType B Γ a A) (Y : HasType B Γ b A)
    (K : HasType B Γ k (packed A a b)) : Path B Γ A b a := by
  have t := Derivation.snd R
  rw [complete_sub, Ty.drop_inst] at t
  exact theorem1011Rezk (.fst R) t.witness X Y (forwardTyped K) (invert X Y K).typed

end Represented
end RSTT.RezkComparison.Internal
