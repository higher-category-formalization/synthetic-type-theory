import TriangulatedModel.SpecCandidates

/-!
# The equivalence predicate for arbitrary candidates

For the candidate m with counit ε ∘ mᴵ, the test sends f to ε ∘ (m ∘ f)ᴵ.
The lifted map uses injective replacements on both flat function types.
On any locus where m is locally invertible the test is an equivalence,
including after an additional ordinary substitution.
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

namespace Crisp.Spec
open Universe.Split
variable {K L : SSet.{u}} {A B C : Fam K}

variable (n : ℕ) (D Y A : Fam K) (m : Y ⟶ (R n).obj A)

def ordinary : maps D Y ⟶ tgt n D A :=
  (Universe.Split.power D).map m ≫ Crisp.ordinary n D A

theorem computes {X : Over K} (f : (product D).obj (base.obj X) ⟶ Y) :
    (parameters D).homEquiv X Y f ≫ points.map (ordinary n D Y A m) =
      (parameters ((P n).obj D)).homEquiv X A (action n D A (f ≫ m)) := by
  rw [ordinary,Functor.map_comp,point_action,← Category.assoc]
  refine Eq.trans ?_ (Crisp.computes n D A (f ≫ m))
  exact congrArg (· ≫ (transpose n D).hom.app A)
    ((parameters D).homEquiv_naturality_right f m).symm

theorem on_raw {j : L ⟶ K} (h : Local j m) :
    Local j (Tests.boxed (ordinary n D Y A m)) := by
  have : IsIso (Tests.boxed (Crisp.ordinary n D A)) := iso n D A
  have e : Tests.boxed (ordinary n D Y A m) =
      Tests.boxed ((Universe.Split.power D).map m) ≫ Tests.boxed (Crisp.ordinary n D A) :=
    (points ⋙ base).map_comp _ _
  rw [e]
  exact (h.power D).boxed.thenIso _

variable (S : Replacement (raw (maps D Y))) (T : Replacement (raw (tgt n D A)))

abbrev forward := Tests.push (ordinary n D Y A m) S T

theorem beta : S.i ≫ forward n D Y A m S T =
    Tests.boxed (ordinary n D Y A m) ≫ T.i := Tests.push_beta _ _ _

abbrev test := Fibers.proof (forward n D Y A m S T)

theorem test_fib : Fibration (test n D Y A m S T) := Fibers.proof_fibration _

variable [Fibration D.hom] [Fibration Y.hom] [Fibration A.hom]

theorem invertible {j : L ⟶ K} (h : Local j m)
    {Γ : Cubes.{u}} (r : Γ ⟶ constant.obj L) (x : Γ ⟶ constant.obj K)
    (e : r ≫ constant.map j = x) : Tests.At (forward n D Y A m S T) x := by
  have := P_fib n D
  have := (on_raw n D Y A m h).restrict (Over.mk x) r e
  have a : WeakEquivalence ((act (Tests.boxed (ordinary n D Y A m))).app (Over.mk x)).left :=
    inferInstance
  have w := (weak_iff _).mp a
  apply (Tests.at_iff _ _).mpr
  intro Q
  apply (Tests.row_extension _ _ _ S T
    (fun _ => Rows.component (maps D Y).hom (maps_fib _ _) (op star))
    (fun _ => Rows.component (tgt n D A).hom (maps_fib _ _) (op star))
    (beta n D Y A m S T)).mpr
  exact (Tests.row_eq _ x Q).mp (w (op Q))

end Crisp.Spec
end RSTT.Triangulated
