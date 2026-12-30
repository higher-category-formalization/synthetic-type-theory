import RezkComparison.ShapeIsoExt
import RezkComparison.FunctionRezk

/-! Preservation of the based isomorphism type under cube substitution. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D E : Ty sig n m} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {s : Point sig n}

set_option maxRecDepth 4096
set_option maxHeartbeats 750000

namespace Shapes

theorem isos_ps {l : Nat} (A : Ty sig n m) (c x y : Tm sig n m) (ρ : PSub sig n l) :
    (isos A c x y).ps ρ = isos (A.ps ρ) (c.ps ρ) (x.ps ρ) (y.ps ρ) := by
  simp only [isos,Ty.ps,Tm.ps,bi_ps,Ty.mixed,Tm.mixed,hom_ps]
  rfl

theorem based_ps {l : Nat} (A : Ty sig n m) (c x : Tm sig n m) (ρ : PSub sig n l) :
    (based A c x).ps ρ = based (A.ps ρ) (c.ps ρ) (x.ps ρ) := by
  simp only [based,fromObj,Ty.ps,Tm.ps,isos_ps,Ty.mixed,Tm.mixed]
  rfl

theorem complete_ps {l : Nat} (A : Ty sig n m) (c : Tm sig n m) (ρ : PSub sig n l) :
    (complete A c).ps ρ = complete (A.ps ρ) (c.ps ρ) := by
  simp only [complete,Ty.isContr,Ty.cone,Ty.fromPoint,Ty.ps,Tm.ps,based_ps,Ty.mixed,Tm.mixed]
  rfl

def pointBased (K : Shape I) (D : Ty sig n m) (d f : Tm sig n m) : Ty sig n m :=
  .shapePi K (based (D.ps .weaken) (d.ps .weaken) f.openSection)

theorem pointBased_sub (K : Shape I) (D : Ty sig n m) (d f : Tm sig n m) (σ : TSub sig n m l) :
    (pointBased K D d f).sub σ =
      pointBased K (D.sub σ) (d.sub σ) (f.sub σ) := by
  simp only [pointBased,Ty.shapePi,Ty.sub,Tm.sub,based_sub,Ty.mixed,Tm.mixed,Tm.openSection_sub]

def pointBasedForm (U : HasType B Γ d (isSegal D)) (F : HasType B Γ f (.diagram K D)) :
    IsType B Γ (pointBased K D d f) :=
  (emptyData F.regular.ctx (basedForm (overSegal K U) F.openSection)).form

structure BasedMatch (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (K : Shape I)
    (D : Ty sig n m) (f u v : Tm sig n m) where
  target : TmEq (B.over K) (Γ.ps .weaken) u.fst.openSection v.openSection.fst (D.ps .weaken)
  arrow : TmEq (B.over K) (Γ.ps .weaken) (compAt u.snd.fst) v.openSection.snd.fst
    (hom (D.ps .weaken) f.openSection u.fst.openSection)

def BasedMatch.sub (h : BasedMatch B Γ K D f u v) (t : TypedSubst B Γ Δ σ) :
    BasedMatch B Δ K (D.sub σ) (f.sub σ) (u.sub σ) (v.sub σ) := by
  have q := h.target.replaceEq (t.over K)
  have k := h.arrow.replaceEq (t.over K)
  simp only [compAt_sub,Tm.sub,Tm.openSection_sub,hom_sub,← Ty.mixed] at q k
  exact ⟨q,k⟩

end Shapes
end RSTT.RezkComparison.Internal
