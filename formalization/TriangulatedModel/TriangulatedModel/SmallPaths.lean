import TriangulatedModel.SmallClosure
import TriangulatedModel.PathInduction

/-!
# Small extension types and small identity types

A lifting problem with a small upper weight has a small solution
display. No size restriction on the contextual endpoints is needed.
The argument uses currying on sections over each small diagram.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open MonoidalCategory MonoidalClosed
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Universe
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] kanQuillenModelCategory

variable {D E B X W : Cubes.{u+1}} {p : E ⟶ B} {q : D ⟶ X}

theorem HasCode.id (X : Cubes.{u+1}) : HasCode (𝟙 X) := by
  apply classify _
  intro j y
  exact small_of_injective (f := fun _ => PUnit.unit) (fun a b _ =>
    Subtype.ext (a.2.trans b.2.symm))

theorem HasCode.pull (hp : HasCode p) {k : D ⟶ E} {x : X ⟶ B}
    (s : IsPullback k q p x) : HasCode q := by
  obtain ⟨a,t,e⟩ := hp
  exact ⟨x ≫ a,k ≫ t,s.paste_horiz e⟩

theorem small_tensor (hW : CellSmall W) (hX : CellSmall X) : CellSmall (W ⊗ X) := by
  intro j d
  have := hW j d
  have := hX j d
  change Small.{u} (((W.obj j).obj d) × ((X.obj j).obj d))
  infer_instance

theorem small_ihom (hp : IsSmall p) (hW : CellSmall W) : IsSmall ((ihom W).map p) := by
  apply small_of_sections
  intro Y x hY
  have := small_sections hp (uncurry x) (small_tensor hW hY)
  let pack : (Over.mk x ⟶ Over.mk ((ihom W).map p)) → (Over.mk (uncurry x) ⟶ Over.mk p) :=
    fun f => Over.homMk (uncurry f.left)
      ((uncurry_natural_right f.left p).symm.trans (congrArg uncurry (Over.w f)))
  apply small_of_injective (f := pack)
  intro a b e
  apply Over.OverMorphism.ext
  apply uncurry_injective
  exact congrArg (fun t => Over.Hom.left t) e

variable {K L : SSet.{u+1}} {i : K ⟶ L}

theorem small_problem (hp : IsSmall p) (P : Problem i p)
    (hL : ∀ d, Small.{u} (L.obj d)) : IsSmall P.π :=
  small_left P.π_snd (small_ihom hp (W := constant.obj L) (fun _ d => hL d))

theorem small_display (hp : IsSmall p) (P : Problem i p)
    (hL : ∀ d, Small.{u} (L.obj d)) (x : X ⟶ P.pt) : IsSmall (Triangulated.display P x) :=
  small_pullback (IsPullback.of_hasPullback P.π x) (small_problem hp P hL)

theorem HasCode.extension (hp : HasCode p) [Mono i] (P : Problem i p)
    (hL : ∀ d, Small.{u} (L.obj d)) (x : X ⟶ P.pt) : HasCode (Triangulated.display P x) := by
  obtain ⟨sp,fp⟩ := (recognized _).mp hp
  exact (recognized _).mpr ⟨small_display sp P hL x,display_fibration _ _⟩

theorem small_pathWeight (d) : Small.{u} (pathWeight.{u+1}.obj d) :=
  small_of_injective SSet.stdSimplex.objEquiv.injective

theorem small_identity (hp : IsSmall p) (a b : X ⟶ E) (h : a ≫ p = b ≫ p) :
    IsSmall (Identity.over p a b h) :=
  small_display hp (Identity.boundary p) small_pathWeight (Identity.data p a b h)

theorem HasCode.identity (hp : HasCode p) (a b : X ⟶ E) (h : a ≫ p = b ≫ p) :
    HasCode (Identity.over p a b h) :=
  hp.extension (Identity.boundary p) small_pathWeight (Identity.data p a b h)

theorem HasCode.diagonal (hp : HasCode p) :
    Identity.refl p ≫ Identity.eval p = Identity.diagonal p ∧
    trivialCofibrations _ (Identity.refl p) ∧ HasCode (Identity.eval p) := by
  have := ((recognized _).mp hp).2
  exact ⟨Identity.refl_over p,Identity.refl_trivial p,
    hp.identity (Identity.left p) (Identity.right p) pullback.condition⟩

end RSTT.Triangulated.Universe
