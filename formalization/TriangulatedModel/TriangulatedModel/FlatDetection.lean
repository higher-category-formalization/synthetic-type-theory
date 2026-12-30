import TriangulatedModel.MappingOut
import TriangulatedModel.ModalCode

/-!
# Interval and simplex tests after replacing flat types

The comparison maps extend the raw maps along trivial cofibrations.
The equivalence tests work for every such extension. The witnesses
are sections of the internal predicate built from homotopy fibers.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


open MonoidalCategory MonoidalClosed

namespace Flat

open Universe.Split

variable {X Y : Cubes.{u}}

abbrev closed (X : Cubes.{u}) := Over.mk (terminal.from X)
def arrow (f : X ⟶ Y) : closed X ⟶ closed Y :=
  Over.homMk f (terminalIsTerminal.hom_ext _ _)

def Invertible (f : X ⟶ Y) :=
  ∃ e : ⊤_ _ ⟶ Fibers.isEquiv (arrow f), e ≫ Fibers.proof (arrow f) = 𝟙 _

theorem internal (f : X ⟶ Y) [IsFibrant X] [IsFibrant Y] :
    Invertible f ↔ WeakEquivalence f := by
  have : Fibration (closed X).hom := inferInstanceAs (Fibration (terminal.from X))
  have : Fibration (closed Y).hom := inferInstanceAs (Fibration (terminal.from Y))
  unfold Invertible
  rw [Fibers.detects]
  constructor
  · intro w
    let x : Over (⊤_ Cubes.{u}) := Over.mk (𝟙 _)
    have s (A : Cubes.{u}) : IsIso (second x (closed A)) :=
      (IsPullback.of_hasPullback (𝟙 _) (terminal.from A)).isIso_snd_of_isIso
    have : WeakEquivalence ((act (arrow f)).app x).left := w
    have := s X
    have := s Y
    exact weakEquivalence_of_precomp_of_fac (act_second (arrow f) x).symm
  · intro w
    have : WeakEquivalence (arrow f).left := w
    exact Fibers.total _ _

structure Model (X : Cubes.{u}) where
  obj : Cubes.{u}
  into : discrete.obj X ⟶ obj
  mono : Mono into
  weak : WeakEquivalence into
  fibrant : IsFibrant obj

attribute [instance] Model.mono Model.weak Model.fibrant

def choose (X : Cubes.{u}) : Model X :=
  let r := replace (closed (discrete.obj X))
  ⟨r.q.left,r.i.left,r.mono,r.weak,(isFibrant_iff_of_isTerminal r.q.hom terminalIsTerminal).mpr r.fib⟩

/-- A model coming from the actual small modal code. -/
def coded {D : Cubes.{u+1}} {k : D ⟶ Universe.Total.{u}} {a : ⊤_ _ ⟶ Universe.U.{u}}
    (s : IsPullback k (terminal.from D) Universe.generic a) : Model D :=
  let r := Modal.flatType s
  let _ := shapeDiscrete.{u+1}.isRightAdjoint
  ⟨r.q.left,r.i.left,r.mono,r.weak,
    (isFibrant_iff_of_isTerminal r.q.hom (terminalIsTerminal.isTerminalObj discrete.{u+1} _)).mpr r.fib⟩

variable (P : Model X) (Q : Model Y)

theorem extend [IsFibrant Y] (f : discrete.obj X ⟶ Y) :
    ∃ g : P.obj ⟶ Y, P.into ≫ g = f := by
  have := (cof_iff _).mpr P.mono
  let sq : CommSq f P.into (terminal.from Y) (terminal.from P.obj) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  exact ⟨sq.lift,sq.fac_left⟩

def push (f : X ⟶ Y) : P.obj ⟶ Q.obj :=
  (extend P (discrete.map f ≫ Q.into)).choose

theorem push_into (f : X ⟶ Y) :
    P.into ≫ push P Q f = discrete.map f ≫ Q.into :=
  (extend P (discrete.map f ≫ Q.into)).choose_spec

theorem invariant {f : X ⟶ Y} {g : P.obj ⟶ Q.obj} (w : P.into ≫ g = discrete.map f ≫ Q.into) :
    Invertible g ↔ WeakEquivalence (point.map f) := by
  rw [internal, ← weakEquivalence_precomp_iff P.into, w, weakEquivalence_postcomp_iff, flat_weak]

theorem axiom5 [IsFibrant X] (h : WeakEquivalence (constI X)) :
    ∃ g : P.obj ⟶ X, P.into ≫ g = counit.app X ∧ Invertible g := by
  obtain ⟨g,w⟩ := extend P (Y := X) (counit.app X)
  exact ⟨g,w,(internal g).mpr (by
    rw [← weakEquivalence_precomp_iff P.into, w]
    exact (discrete_iff X).mpr h)⟩

theorem test5 [IsFibrant X] (g : P.obj ⟶ X) (w : P.into ≫ g = counit.app X) :
    Invertible g ↔ WeakEquivalence (constI X) := by
  rw [internal, ← weakEquivalence_precomp_iff P.into, w, discrete_iff]

abbrev Hom (A X : Cubes.{u}) := (ihom A).obj X
abbrev simplex (n : ℕ) := represent.{u} (Shape.chain ⦋n⦌)

theorem axiom6 (f : X ⟶ Y)
    (p : ∀ n, Model (Hom (represent (Shape.cube n)) X))
    (q : ∀ n, Model (Hom (represent (Shape.cube n)) Y)) :
    WeakEquivalence f ↔ ∀ n, Invertible (push (p n) (q n) ((ihom _).map f)) := by
  rw [separate_maps]
  exact forall_congr' fun n => (invariant _ _ (push_into (p n) (q n) ((ihom (represent (Shape.cube n))).map f))).symm

theorem axiom7 (R : Resolution X) (n : ℕ)
    (p : Model (Hom (simplex n) X)) (q : Model (Hom (simplex n) R.target)) :
    Invertible (push p q ((ihom _).map R.unit)) :=
  (invariant p q (push_into p q _)).mpr (simplex_maps R n)

def constant (X : Cubes.{u}) : X ⟶ Hom interval X :=
  MonoidalClosed.curry (CartesianMonoidalCategory.snd _ _)

def ordinary : tensorRight interval.{u} ⊣ ihom interval :=
  (ihom.adjunction _).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight _)

theorem constant_eq :
    constI X ≫ (cylinder.rightAdjointUniq ordinary).hom.app X = constant X := by
  have w : constI X = cylinder.homEquiv X X (CartesianMonoidalCategory.fst _ _) := rfl
  rw [w, compare_right]
  rfl

theorem discrete_internal [IsFibrant X] (g : P.obj ⟶ X) (w : P.into ≫ g = counit.app X) :
    Invertible g ↔ Invertible (constant X) := by
  have := preserve_fibrant (Simplicial.hom_quillen interval) X
  rw [test5 _ _ w, internal, ← constant_eq, weakEquivalence_postcomp_iff]

theorem intro5 [IsFibrant X] (h : Invertible (constant X)) :
    ∃ g : P.obj ⟶ X, P.into ≫ g = counit.app X ∧ Invertible g := by
  obtain ⟨g,w⟩ := extend P (Y := X) (counit.app X)
  exact ⟨g,w,(discrete_internal P g w).mpr h⟩

theorem internal6 (f : X ⟶ Y) [IsFibrant X] [IsFibrant Y]
    (p : ∀ n, Model (Hom (represent (Shape.cube n)) X))
    (q : ∀ n, Model (Hom (represent (Shape.cube n)) Y)) :
    Invertible f ↔ ∀ n, Invertible (push (p n) (q n) ((ihom _).map f)) :=
  (internal f).trans (axiom6 f p q)

theorem internal_criterion (R : Resolution X) [IsFibrant X] :
    Simplicial.IsSimp X ↔ Invertible R.unit := by
  have := R.fibrant
  exact (Simplicial.criterion R).trans (internal R.unit).symm

theorem internal_out (R : Resolution X) [IsFibrant Y] (h : Simplicial.IsSimp Y) :
    Invertible ((pre R.unit).app Y) := by
  have := preserve_fibrant (Simplicial.hom_quillen X) Y
  have := preserve_fibrant (Simplicial.hom_quillen R.target) Y
  exact (internal _).mpr (Simplicial.mapping_out R h)

end Flat
end RSTT.Triangulated
