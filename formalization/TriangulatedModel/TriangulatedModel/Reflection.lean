import TriangulatedModel.ChainRestriction
import TriangulatedModel.InternalSimp

/-!
# A chosen left exact simplicial reflection

The right Kan extension of the restriction is already derived on
fibrant inputs. Both functors preserve pullbacks. The composite
preserves smallness of fibers, tested by sections.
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
namespace Reflect

open Universe
local instance : embed.{u}.IsRightAdjoint := inclusion.isRightAdjoint


abbrev L : Cubes.{u} ⥤ Cubes.{u} := restrict ⋙ embed
abbrev η : 𝟭 _ ⟶ L.{u} := inclusion.unit

variable {X Y E B : Cubes.{u}}

theorem fib (p : E ⟶ B) [Fibration p] : Fibration (L.map p) :=
  embed_fibration (Chain.reedy p)

theorem fibrant (X : Cubes.{u}) [IsFibrant X] : IsFibrant (L.obj X) := by
  have := Chain.restrict_fibrant X
  exact preserve_fibrant inclusion_quillen (restrict.obj X)

theorem lex {l : E ⟶ X} {p : E ⟶ B} {q : X ⟶ Y} {f : B ⟶ Y}
    (t : IsPullback l p q f) : IsPullback (L.map l) (L.map p) (L.map q) (L.map f) :=
  t.map L

def unit_terminal : IsTerminal (L.obj (⊤_ Cubes.{u})) :=
  terminalIsTerminal.isTerminalObj L.{u} _

theorem counit (X : Cubes.{u}) : IsIso (restrict.map (η.app X)) := by
  have e := inclusion.left_triangle_components X
  rw [← IsIso.eq_comp_inv] at e
  rw [show restrict.map (η.app X) = _ from e,Category.id_comp]
  exact inferInstanceAs (IsIso (inv (inclusion.counit.app (restrict.obj X))))

theorem unit_simplex (X : Cubes.{u}) (n : ℕ) :
    WeakEquivalence ((mapping (represent (Shape.chain ⦋n⦌))).map (η.app X)) := by
  have := counit X
  exact (Represent.weak _ _).mpr
    (inferInstanceAs (WeakEquivalence ((restrict.map (η.app X)).app (op ⦋n⦌))))

theorem simplicial (X : Cubes.{u}) : Simplicial.IsSimp (L.obj X) := Simplicial.embedded _

def resolution (X : Cubes.{u}) [IsFibrant X] : Resolution X :=
  ⟨restrict.obj X,𝟙 _,inferInstance,inferInstance,Chain.restrict_fibrant X⟩

theorem unit_eq (X : Cubes.{u}) [IsFibrant X] : (resolution X).unit = η.app X :=
  inclusion.homEquiv_id _

theorem criterion (X : Cubes.{u}) [IsFibrant X] :
    Simplicial.IsSimp X ↔ WeakEquivalence (η.app X) := by
  rw [← unit_eq]
  exact Simplicial.criterion _

theorem internal (X : Cubes.{u}) [IsFibrant X] :
    Nonempty (⊤_ _ ⟶ Simplicial.Test.type X) ↔ Flat.Invertible (η.app X) := by
  rw [← unit_eq]
  exact Simplicial.Test.reflection_iff _ _

theorem universal (X : Cubes.{u}) [IsFibrant X] [IsFibrant Y] (h : Simplicial.IsSimp Y) :
    Flat.Invertible ((pre (η.app X)).app Y) := by
  rw [← unit_eq]
  exact Flat.internal_out _ h

private theorem simplex_flat (f : X ⟶ Y) (n : ℕ) (h : WeakEquivalence ((mapping (Flat.simplex n)).map f))
    (p : Flat.Model (Flat.Hom (Flat.simplex n) X)) (q : Flat.Model (Flat.Hom (Flat.simplex n) Y)) :
    Flat.Invertible (Flat.push p q ((ihom (Flat.simplex n)).map f)) :=
  (Flat.invariant p q (Flat.push_into p q _)).mpr h

theorem axiom7 (X : Cubes.{u}) (n : ℕ)
    (p : Flat.Model (Flat.Hom (Flat.simplex n) X))
    (q : Flat.Model (Flat.Hom (Flat.simplex n) (L.obj X))) :
    Flat.Invertible (Flat.push p q ((ihom _).map (η.app X))) := by
  exact simplex_flat (η.app X) n (unit_simplex X n) p q

section Size
variable {E B X : Cubes.{u+1}} {p : E ⟶ B} (x : X ⟶ L.obj B)

def read (a : Over.mk x ⟶ Over.mk (L.map p)) : restrict.obj X ⟶ restrict.obj E :=
  (inclusion.homEquiv X (restrict.obj E)).symm a.left

theorem read_over (a : Over.mk x ⟶ Over.mk (L.map p)) :
    read x a ≫ restrict.map p = (inclusion.homEquiv X (restrict.obj B)).symm x := by
  unfold read
  rw [← inclusion.homEquiv_naturality_right_symm]
  exact congrArg (inclusion.homEquiv X (restrict.obj B)).symm (Over.w a)

theorem small {E B : Cubes.{u+1}} {p : E ⟶ B} (hp : IsSmall p) : IsSmall (L.map p) := by
  apply small_of_sections
  intro X x hX
  let g := (inclusion.homEquiv X (restrict.obj B)).symm x
  let obj (j d : SimplexCategoryᵒᵖ) := ((restrict.obj X).obj j).obj d
  let fiber (j d : SimplexCategoryᵒᵖ) (y : obj j d) :=
    Fiber (raw.map p) (I := (Shape.incl.op.obj j,d)) ((g.app j).app d y)
  have : ∀ j d, Small.{u} (obj j d) := fun j d => hX _ d
  have : ∀ j d y, Small.{u} (fiber j d y) := fun _ _ _ => hp _ _
  let pack : (Over.mk x ⟶ Over.mk (L.map p)) → ∀ j d y, fiber j d y :=
    fun a j d y => ⟨((read x a).app j).app d y,by
      have t := NatTrans.congr_app (NatTrans.congr_app (read_over x a) j) d
      exact ConcreteCategory.congr_hom t y⟩
  apply small_of_injective (f := pack)
  intro a b e
  apply Over.OverMorphism.ext
  apply (inclusion.homEquiv X (restrict.obj E)).symm.injective
  ext j d y
  exact congrArg Subtype.val (congrFun (congrFun (congrFun e j) d) y)

theorem classified (hp : HasCode p) : HasCode (L.map p) := by
  obtain ⟨s,f⟩ := (recognized _).mp hp
  exact (recognized _).mpr ⟨small s,fib _⟩

end Size
end Reflect
end RSTT.Triangulated
