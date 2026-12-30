import ReedyModal.Locked

/-! A product open in codes of either polarity and a dependent space
variable. Its ordinary domain is pulled from a fibrant flat base. -/
open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Transfer.Geometric Families.Covariant Inverse Transport
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

namespace Resolved
variable {B E X Y : Double.{u}} {p : Hom E B}
namespace Products
open OpenCodes
universe v
variable {V W : Names.{v}} {D Γ Δ : Double.{u+1}} (R : Flat D)
  (a : Codes.Code R.total) (g : Hom Γ R.total)
  (f : CodesPi.Space (Codes.Extend (a.comp g)))

def environment (ρ : Env V Γ) : Env (More V) (Codes.Extend (a.comp g)) :=
  assign (pull ρ (CodesPi.display (a.comp g))) f

def denote (ρ : Env V Γ) (b : Code (More V) true) : CodesPi.Space Γ :=
  pi R a g (eval (environment R a g f ρ) b)

theorem decode (ρ : Env V Γ) (b : Code (More V) true) :
    embed.comp (denote R a g f ρ b) =
      Codes.pi (a := a.comp g) (embed.comp (eval (environment R a g f ρ) b)) :=
  pi_el R a g _

theorem substitution (ρ : Env W Γ) (σ : Sub V W)
    (t : Code (More W) true) (b : Code (More V) true) :
    denote R a g f ρ (b.subst (extend σ t)) =
      denote R a g (eval (environment R a g f ρ) t) (replace ρ σ) b := by
  simp only [denote,environment,eval_subst,assign_extend,replace_pull]

theorem natural (ρ : Env V Γ) (b : Code (More V) true) (i : Hom Δ Γ) :
    denote R a (g.comp i) (f.comp (lift Codes.d (a.comp g) i)) (pull ρ i) b =
      (denote R a g f ρ b).comp i := by
  have h : Eq (α := Env (More V) (Codes.Extend (a.comp (g.comp i))))
      (environment R a (g.comp i) (f.comp (lift Codes.d (a.comp g) i)) (pull ρ i))
      (pull (environment R a g f ρ) (lift Codes.d (a.comp g) i)) := by
    simp only [environment, assign_pull, pull_twice]
    rfl
  unfold denote
  rw [h,eval_pull]
  exact pi_pull R a g _ i

end Products
end Resolved
end
end RSTT.Simplicial.DirectedUniverse.Modal
