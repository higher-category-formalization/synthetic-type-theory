import TriangulatedModel.Rows

/-! Preservation of fiber size by the four modes, including iterated composites.
For sharp a fiber embeds in the product of the fibers over all vertices. -/
open CategoryTheory Opposite TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Modal
open Universe
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

def Bounded (F : Cubes.{u+1} ⥤ Cubes.{u+1}) : Prop :=
  ∀ ⦃E B : Cubes.{u+1}⦄ (p : E ⟶ B), IsSmall p → IsSmall (F.map p)

theorem plain_bounded : Bounded (𝟭 Cubes.{u+1}) := fun _ _ _ h => h

theorem flat_bounded : Bounded discrete.{u+1} :=
  fun _ _ _ h j => h (op star,j.2)

theorem op_bounded : Bounded opposite.{u+1} :=
  fun _ _ _ h j => h (reverse.op.obj j.1,j.2)

theorem sharp_bounded : Bounded sharp.{u+1} := by
  intro E B p hp j x
  let V := star ⟶ j.1.unop
  let y : V → (raw.obj B).obj (op star,j.2) := x
  have : ∀ a : V, Small.{u} (Fiber (raw.map p) (y a)) := fun a => hp _ (y a)
  let pack : Fiber (raw.map (sharp.map p)) x → ∀ a : V, Fiber (raw.map p) (y a) :=
    fun z a => ⟨z.val a,congrFun z.2 a⟩
  apply small_of_injective (f := pack)
  intro a b e
  apply Subtype.ext
  funext v
  exact congrArg Subtype.val (congrFun e v)

theorem Bounded.comp {F G : Cubes.{u+1} ⥤ Cubes.{u+1}} (h : Bounded F) (g : Bounded G) :
    Bounded (F ⋙ G) := fun _ _ p hp => g (F.map p) (h p hp)

end RSTT.Triangulated.Modal
