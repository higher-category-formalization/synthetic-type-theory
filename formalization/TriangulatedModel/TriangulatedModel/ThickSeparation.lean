import TriangulatedModel.ThickCounter

/-!
# The missing separation property

This comparison applies both to all substitutions and to the
ordinary ones, which use the same underlying shapes. For a class
closed under ordinary restrictions and containing the standard
maps to the interval, endpoint detection, the polynomial law, and
separation by vertices are equivalent.
-/
open CategoryTheory Opposite TinyInterval.Derived
open scoped Simplicial
namespace RSTT.IntervalSite
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000


variable {X Y : Object}

structure Class where
  accepts : ∀ {X : Object}, Value X → Prop
  standard : ∀ {X : Object} (f : Points X →o Fin 2), accepts (X := X) (IntervalSite.standard f)
  pre : ∀ {X Y : Object} (f : X.shape ⟶ Y.shape) (i : Value Y), accepts i →
    accepts (reindex (ordinary.map f) i)

def full : Class where
  accepts _ := True
  standard _ := trivial
  pre _ _ _ := trivial

def original : Class where
  accepts i := i = standard i.base
  standard _ := rfl
  pre f i h := by rw [h]; rfl

def vertex (x : Points X) : unit ⟶ X := standard (OrderHom.const _ x)

def polynomial {X : Object} (f : Value (next X)) : Value (next X) :=
  reindex (drop X) (start f) ⊔ (reindex (drop X) (finish f) ⊓ (axis X : Value (next X)))

theorem normal_base (f : Value (next X)) : f.base = (polynomial f).base := by
  apply OrderHom.ext
  funext z
  obtain ⟨x,t⟩ := z
  have h : f.base (x,0) ≤ f.base (x,1) := f.base.monotone ⟨le_rfl,(by decide : (0 : Fin 2) ≤ 1)⟩
  change (show Fin 2 from f.base (x,t)) =
    (show Fin 2 from f.base (x,0)) ⊔ ((show Fin 2 from f.base (x,1)) ⊓ t)
  rcases (show t = 0 ∨ t = 1 from by omega) with rfl|rfl
  · exact (show ∀ p q : Fin 2, p = p ⊔ (q ⊓ 0) from by decide) _ _
  · exact (show ∀ p q : Fin 2, p ≤ q → q = p ⊔ (q ⊓ 1) from by decide) _ _ h

theorem standard_polynomial (f : Value (next X)) (a : start f = standard (start f).base)
    (b : finish f = standard (finish f).base) :
    polynomial f = standard (polynomial f).base := by
  rw [polynomial,a,b]
  rfl

theorem start_pull (f : Value (next X)) :
    start f = reindex (ordinary.map (Shape.graph (P := X.shape)
      (show Points X →o Fin 2 from OrderHom.const _ (0 : Fin 2)))) f := rfl

theorem finish_pull (f : Value (next X)) :
    finish f = reindex (ordinary.map (Shape.graph (P := X.shape)
      (show Points X →o Fin 2 from OrderHom.const _ (1 : Fin 2)))) f := rfl

namespace Class
variable (C : Class)

def Separated : Prop :=
  ∀ ⦃X : Object⦄ (f g : Value X), C.accepts f → C.accepts g →
    (∀ x : Points X, reindex (vertex x) f = reindex (vertex x) g) → f = g

def ByChains : Prop :=
  ∀ ⦃X : Object⦄ (f g : Value X), C.accepts f → C.accepts g →
    (∀ {d : SimplexCategory} (p : chain.obj d ⟶ X), reindex p f = reindex p g) → f = g

def Endpoints : Prop :=
  ∀ ⦃X : Object⦄ (f g : Value (next X)), C.accepts f → C.accepts g →
    start f = start g → finish f = finish g → f = g

def Normal : Prop :=
  ∀ ⦃X : Object⦄ (f : Value (next X)), C.accepts f → f = polynomial f

theorem start_mem (f : Value (next X)) (h : C.accepts f) : C.accepts (start f) := by
  rw [start_pull]
  exact C.pre _ f h

theorem finish_mem (f : Value (next X)) (h : C.accepts f) : C.accepts (finish f) := by
  rw [finish_pull]
  exact C.pre _ f h

theorem cube_standard (d : C.Endpoints) (n : Nat) (f : Value (cube n)) (h : C.accepts f) :
    f = IntervalSite.standard f.base := by
  induction n with
  | zero => exact chain_rigid (d := ⦋0⦌) f
  | succ n ih =>
    change Value (next (cube n)) at f
    apply d f _ h (C.standard _)
    · exact ih (start f) (C.start_mem f h)
    · exact ih (finish f) (C.finish_mem f h)

theorem all_standard (d : C.Endpoints) (f : Value X) (h : C.accepts f) :
    f = IntervalSite.standard f.base := by
  obtain ⟨n,s,r,e⟩ := Shape.retract X.shape
  have k := C.cube_standard d n _ (C.pre r f h)
  have g : (ordinary.map r ≫ (show X ⟶ I from f)) =
      ordinary.map r ≫ (show X ⟶ I from IntervalSite.standard f.base) := k
  have u := congrArg (ordinary.map s ≫ ·) g
  rw [← Category.assoc,← Category.assoc,← ordinary.map_comp,e,ordinary.map_id,
    Category.id_comp,Category.id_comp] at u
  exact u

theorem endpoints_separate (d : C.Endpoints) : C.Separated := by
  intro X f g a b e
  have r : f.base = g.base := by
    apply OrderHom.ext
    funext x
    exact congrArg global (e x)
  exact (C.all_standard d f a).trans ((congrArg IntervalSite.standard r).trans (C.all_standard d g b).symm)

theorem separate_chains (d : C.Separated) : C.ByChains := by
  intro X f g a b e
  exact d f g a b (fun x => e (d := ⦋0⦌) (vertex x))

theorem chains_standard (d : C.ByChains) (f : Value X) (h : C.accepts f) :
    f = IntervalSite.standard f.base := by
  apply d f _ h (C.standard _)
  intro k p
  exact (chain_rigid (p ≫ (show X ⟶ I from f))).trans
    (chain_rigid (p ≫ (show X ⟶ I from IntervalSite.standard f.base))).symm

theorem chains_normal (d : C.ByChains) : C.Normal := by
  intro X f a
  exact (C.chains_standard d f a).trans
    ((congrArg IntervalSite.standard (normal_base f)).trans
      (standard_polynomial f (C.chains_standard d _ (C.start_mem f a))
        (C.chains_standard d _ (C.finish_mem f a))).symm)

theorem normal_detects (d : C.Normal) : C.Endpoints := by
  intro X f g a b u v
  exact (d f a).trans ((by rw [polynomial,polynomial,u,v] : polynomial f = polynomial g).trans (d g b).symm)

theorem normal_iff : C.Normal ↔ C.Separated :=
  ⟨fun h => C.endpoints_separate (C.normal_detects h),fun h => C.chains_normal (C.separate_chains h)⟩

theorem endpoints_iff : C.Endpoints ↔ C.ByChains :=
  ⟨fun h => C.separate_chains (C.endpoints_separate h),fun h => C.normal_detects (C.chains_normal h)⟩

end Class

theorem original_separated : original.Separated := by
  intro X f g a b e
  have r : f.base = g.base := by
    apply OrderHom.ext
    funext x
    exact congrArg global (e x)
  exact Eq.trans a ((congrArg standard r).trans (Eq.symm b))

theorem full_not_separated : ¬full.ByChains := by
  intro h
  exact visible (h _ _ trivial trivial chain_zero)

end
end RSTT.IntervalSite
