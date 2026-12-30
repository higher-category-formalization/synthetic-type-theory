import Foundation.RSTT.Simplicial.Functors.Functor
import Foundation.RSTT.Ordinary.Derived.Identity.ComposeFiber

/-!
# Pairings for the naturality and horizontal composition squares

Work with two inputs in the same context, including at local points
of a face. Fixing an input gives the corresponding diagram action.
-/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}

structure Pairing (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (D A E : Ty sig n m) where
  op : Tm sig n m → Tm sig n m → Tm sig n m
  act : Tm sig (n+1) m → Tm sig (n+1) m → Tm sig (n+1) m
  typed : ∀ {u x}, HasType B Γ u D → HasType B Γ x A → HasType B Γ (op u x) E
  congr : ∀ {I : Cube sig} (K : Shape I) {t r u v},
    TmEq (B.over K) (Γ.ps .weaken) t r (D.ps .weaken) →
    TmEq (B.over K) (Γ.ps .weaken) u v (A.ps .weaken) →
    TmEq (B.over K) (Γ.ps .weaken) (act t u) (act r v) (E.ps .weaken)
  weak : ∀ u x, act (Tm.ps .weaken u) (Tm.ps .weaken x) = (op u x).ps .weaken
  change : ∀ t u p, (act t u).ps (changePoint p) =
    act (t.ps (changePoint p)) (u.ps (changePoint p))

namespace Pairing

def left (L : Pairing B Γ D A E) (F : HasType B Γ f D) : DiagramAction B Γ A E where
  obj := L.op f
  act := L.act (f.ps .weaken)
  typed e := L.typed F e
  congr {_} K {_ _} e := L.congr K (.refl (F.rebase (.enter F.regular.ctx.wf K))) e
  weak := L.weak f
  change t p := by rw [L.change, Tm.ps_comp, weak_change]

def right (L : Pairing B Γ D A E) (X : HasType B Γ x A) : DiagramAction B Γ D E where
  obj u := L.op u x
  act u := L.act u (x.ps .weaken)
  typed e := L.typed e X
  congr {_} K {_ _} e := L.congr K e (.refl (X.rebase (.enter X.regular.ctx.wf K)))
  weak u := L.weak u x
  change t p := by rw [L.change, Tm.ps_comp, weak_change]

def application (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A D : Ty sig n m) :
    Pairing B Γ (A.arrow D) A D where
  op := Tm.app
  act := Tm.app
  typed F X := F.applyArrow X
  congr := by
    intro _ L t r u v e h
    rw [Ty.arrow_ps] at e
    exact appEq e h
  weak _ _ := rfl
  change _ _ _ := rfl

theorem compose_ps {l : Nat} (g f : Tm sig n m) (ρ : PSub sig n l) :
    (Tm.compose g f).ps ρ = Tm.compose (g.ps ρ) (f.ps ρ) := by
  simp only [Tm.compose, Tm.ps, Tm.mixed]
  rfl

def composeEq (U : TmEq B Γ j k (D.arrow E)) (V : TmEq B Γ f g (A.arrow D)) :
    TmEq B Γ (.compose j f) (.compose k g) (A.arrow E) := by
  let t := V.regular.out.1.openPi.1
  have u := U.weaken t.extend
  simp only [Judgment.sub, Ty.arrow_sub] at u
  exact .lamEq t (appEq u V.expandEq)

def compose (B : Base (Language.mk theory decls) n) (Γ : Ctx sig n m) (A D E : Ty sig n m) :
    Pairing B Γ (D.arrow E) (A.arrow D) (A.arrow E) where
  op := Tm.compose
  act := Tm.compose
  typed G F := F.composeArrow G
  congr := by
    intro _ L t r u v e h
    rw [Ty.arrow_ps] at e h ⊢
    exact composeEq e h
  weak g f := (compose_ps g f _).symm
  change t u p := compose_ps t u _

end Pairing
end RSTT.Simplicial.Segal
