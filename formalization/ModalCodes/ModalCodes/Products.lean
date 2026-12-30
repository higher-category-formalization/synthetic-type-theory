import ModalCodes.Flat
import ModalCodes.Binder

/-!
# Products indexed by families over flat parameters

Every display over the horizontal constant presheaf has backward lifts. It
follows that a domain pulled back from such a parameter can index a family of
spaces. This includes decoded ordinary codes.
-/
namespace RSTT.Simplicial.DirectedUniverse.Modal.OpenCodes
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension RSTT.Simplicial.DirectedUniverse.Modal.Opposite
universe u v w
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

namespace Geometry
open Transfer.Geometric

variable {W : Double.{v}} {X : Double.{u}} {m n k : Nat}

private theorem const_pull (f : Hom (prod W (simplex k)) (flat X))
    (z : (prod W (simplex k)).level m n) {j : Nat} (a : Transfer.Arrow j m) :
    f.app (W.pull a (.id n) z.1, z.2.comp a) = f.app z :=
  (f.nat a (.id n) z).trans (X.id _)

private theorem at_zero (f : Hom (prod W (simplex k)) (flat X)) (w : W.level 0 n)
    (i : Transfer.Arrow 0 k) :
    f.app (w, i) = f.app (W.pull (constAt (m := k) 0) (.id n) w, .id k) := by
  refine Eq.trans ?_ (const_pull f _ i)
  apply congrArg f.app
  refine Prod.ext ?_ rfl
  rw [W.comp]
  have h : (constAt (m := k) 0).comp i = Transfer.Arrow.id 0 :=
    Transfer.Arrow.ext fun _ => (show ∀ x y : Fin 1, x = y by decide) _ _
  rw [h]
  exact (W.id w).symm

theorem constant (f : Hom (prod W (simplex k)) (flat X)) (w : W.level m n)
    (a b : Transfer.Arrow m k) : f.app (w,a) = f.app (w,b) := by
  rw [← const_pull f (w,a) (Transfer.Arrow.vertex 0),
    ← const_pull f (w,b) (Transfer.Arrow.vertex 0)]
  exact (at_zero f _ _).trans (at_zero f _ _).symm

theorem flat_backward {E : Double.{u}} (p : Hom E (flat X)) : Backward p := by
  intro W g f h
  refine ⟨g.comp (fst W intervalObject),rfl,Hom.ext ?_⟩
  intro m n z
  exact (Hom.at h z.1).trans (constant f z.1 (constAt 1) z.2)

variable {Γ Δ B : Double.{u+1}}

theorem from_flat (a : Codes.Code (flat B)) (g : Hom Γ (flat B)) :
    CodesPi.Against (a.comp g) :=
  CodesPi.pull (flat_backward (CodesPi.display a)) g

def flatPi (a : Codes.Code (flat B)) (g : Hom Γ (flat B))
    (b : CodesPi.Space (Codes.Extend (a.comp g))) : CodesPi.Space Γ :=
  CodesPi.pi (from_flat a g) b

theorem flatPi_el (a : Codes.Code (flat B)) (g : Hom Γ (flat B))
    (b : CodesPi.Space (Codes.Extend (a.comp g))) :
    embed.comp (flatPi a g b) = Codes.pi (a := a.comp g) (embed.comp b) :=
  CodesPi.pi_el (from_flat a g) b

theorem flatPi_pull (a : Codes.Code (flat B)) (g : Hom Γ (flat B))
    (b : CodesPi.Space (Codes.Extend (a.comp g))) (i : Hom Δ Γ) :
    flatPi a (g.comp i) (b.comp (lift Codes.d (a.comp g) i)) = (flatPi a g b).comp i :=
  CodesPi.pi_pull (from_flat a g) b i

/-- The variance restriction disappears for an ordinary function space
over a flat context. No reversal or replacement of the domain is needed. -/
def ordinary (a b : CodesPi.Space (flat B)) : CodesPi.Space (flat B) :=
  flatPi (embed.comp a) (.id _) (b.comp (CodesPi.display (embed.comp a)))

theorem ordinary_el (a b : CodesPi.Space (flat B)) :
    embed.comp (ordinary a b) = Codes.pi (a := embed.comp a)
      (embed.comp (b.comp (CodesPi.display (embed.comp a)))) :=
  flatPi_el (embed.comp a) (.id _) _

end Geometry

end
end RSTT.Simplicial.DirectedUniverse.Modal.OpenCodes
