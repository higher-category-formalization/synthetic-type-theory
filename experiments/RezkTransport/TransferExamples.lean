import SectionTransfer.PathAction

/-! Read both endpoints in the same legal environment. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open RSTT.RezkComparison Internal
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {L : Open.Profile} {M : Open.Model.{u} L} {n m : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m}
  {A D : Ty sig n m} {P : Ty sig n (m+1)}
  {x y c d f a b u k e : Tm sig n m}
  {W V : Double.{u}} {ρ : Open.Env (stage B) m W}

example (S : HasType B Γ c (isSegal A)) (C : Covariant B Γ A P)
    (X : HasType B Γ x A) (E : HasType B Γ e (.path A x y)) (U : HasType B Γ u (fiberAt P x))
    (l : Legal (@M.table) Γ ρ) (g : Hom V W) :
    ∃ (T : FamilyAt W) (s t : T.Value) (p : Hom V (paths T.d).H),
      Eval (@M.table) ρ (action C.proof.term (pathArrow A c x y (identityIso S X).term e) u)
        (T.elem s) ∧ Eval (@M.table) ρ (.transport A P x y e u) (T.elem t) ∧
      (paths T.d).source.comp p = s.map.comp g ∧ (paths T.d).target.comp p = t.map.comp g := by
  obtain ⟨T,s,t,p,_,a,b,_,_,r⟩ := Real.read107 (M := M) S C X E U l
  exact ⟨T,s,t,p.comp g,a,b,r g⟩

example (S : HasType B Γ c (isSegal A)) (T : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (X : HasType B Γ x A) (Y : HasType B Γ y A)
    (E : HasType B Γ e (.path A x y)) :
    Real.RelativePath M B Γ (isos D d (f.app x) (f.app y))
      (mapIso S T F X Y (pathIso S X Y E)).term
      ((idtoiso D d (f.app x) (f.app y) (identityIso T (F.applyArrow X)).term).app
        (.ap A D f x y e)) :=
  Real.read108 S T F X Y E

example (S : HasType B Γ c (isSegal A)) (X : HasType B Γ a A) (Y : HasType B Γ b A)
    (K : HasType B Γ k (Represented.packed A a b)) :
    Real M B Γ (bi A c b a ((Yoneda.evid a).app (Represented.forward k))) :=
  Real.represented1011 S X Y K

example (X : HasType B Γ a A) (Y : HasType B Γ b A)
    (R : Real M B Γ (rezk A)) (K : Real M B Γ (Represented.packed A a b)) :
    Real.RelativePath M B Γ A b a :=
  Real.identifyAt X Y R K

end
end RSTT.Simplicial.Split.External
