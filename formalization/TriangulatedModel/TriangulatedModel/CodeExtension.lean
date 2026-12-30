import TriangulatedModel.SimplicialCodes

/-!
# Extending a simplicial code across a mono invisible on chains

Extend the reflected family first. Small equivalence extension then
restores the given family on the boundary. The restored comparison
is the relative unit since maps to a right Kan extension are
determined on chains.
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


namespace Codes

variable {A B D E V : Cubes.{u+1}} {i : A ⟶ B}

theorem cancel_chain [IsIso (restrict.map i)] {T : Simplices.{u+1}}
    {l r : B ⟶ embed.obj T} (h : i ≫ l = i ≫ r) : l = r := by
  apply (inclusion.homEquiv B T).symm.injective
  apply (cancel_epi (restrict.map i)).mp
  rw [← inclusion.homEquiv_naturality_left_symm, ← inclusion.homEquiv_naturality_left_symm,h]

variable [IsIso (restrict.map i)]

def across (i : A ⟶ B) [IsIso (restrict.map i)] : B ⟶ L.obj A :=
  η.app B ≫ embed.map (inv (restrict.map i))

theorem across_left : i ≫ across i = η.app A := by
  rw [across,← Category.assoc,show i ≫ η.app B = η.app A ≫ L.map i from η.naturality i,Category.assoc]
  change _ ≫ embed.map (restrict.map i) ≫ _ = _
  rw [← embed.map_comp, IsIso.hom_inv_id, embed.map_id,Category.comp_id]

theorem across_right : across i ≫ L.map i = η.app B := by
  change (η.app B ≫ embed.map _) ≫ embed.map (restrict.map i) = _
  rw [Category.assoc,← embed.map_comp,IsIso.inv_hom_id,embed.map_id]
  exact Category.comp_id _

variable {p : D ⟶ A} {q : V ⟶ B} {n : V ⟶ L.obj D}

theorem restore (s : IsPullback n q (L.map p) (across i))
    {f : E ⟶ V} {k : D ⟶ E} [WeakEquivalence f]
    (e : k ≫ f ≫ n = η.app D) (t : IsPullback p k i (f ≫ q)) : Local (f ≫ q) := by
  have : IsIso (restrict.map k) := (t.flip.map restrict).isIso_fst_of_isIso
  have u : IsPullback (n ≫ L.map k) q (L.map (f ≫ q)) (η.app B) := by
    have w := s.paste_horiz (lex t.flip)
    rw [across_right] at w
    exact w
  have c : f ≫ n ≫ L.map k = η.app E := by
    apply cancel_chain (i := k)
    rw [← Category.assoc f, ← Category.assoc, ← Category.assoc, Category.assoc k f n,e]
    exact (η.naturality k).symm
  have eq : f ≫ u.flip.isoPullback.hom = (unit (f ≫ q)).left := by
    apply (square (f ≫ q)).hom_ext
    · rw [Category.assoc,unit_second]
      exact (congrArg (f ≫ ·) u.flip.isoPullback_hom_snd).trans c
    · rw [Category.assoc,unit_first]
      exact congrArg (f ≫ ·) u.flip.isoPullback_hom_fst
  unfold Local
  rw [← eq]
  infer_instance

theorem transfer (i : A ⟶ B) [Mono i] [IsIso (restrict.map i)]
    (hA : CellSmall A) (hB : CellSmall B) (s : IsPullback n q (L.map p) (across i))
    (hp : HasCode p) (hd : Local p) :
    ∃ (E : Cubes.{u+1}) (k : D ⟶ E) (r : E ⟶ B),
      IsPullback k p r i ∧ HasCode r ∧ Local r := by
  obtain ⟨sp,fp⟩ := (recognized _).mp hp
  obtain ⟨sq,fq⟩ := (recognized _).mp ((classified hp).pull s)
  have : WeakEquivalence (unit p).left := hd
  have e : toTotal p ≫ L.map p = ((family p).hom ≫ i) ≫ across i := by
    rw [Category.assoc,across_left,(square p).w]
  let m := s.lift (toTotal p) ((family p).hom ≫ i) e
  have mn : m ≫ n = toTotal p := s.lift_fst _ _ _
  have mq : m ≫ q = (family p).hom ≫ i := s.lift_snd _ _ _
  have t : IsPullback m (family p).hom q i := by
    refine IsPullback.of_right ?_ mq s
    rw [mn,across_left]
    exact square p
  obtain ⟨E,k,f,w,st,hf,wf,hE⟩ := small_equivalence_extension i p q _ _ t.flip (unit p).left
    (unit_first p) (cells_of_small _ sp hA) hA hB (cells_of_small _ sq hB)
  exact ⟨E,k,f ≫ q,st.flip,(recognized _).mpr ⟨small_of_cells _ hE,hf⟩,
    restore s (by rw [← Category.assoc,w,Category.assoc,mn,unit_second]) st⟩

theorem extend (i : A ⟶ B) [Mono i] [IsIso (restrict.map i)]
    (hA : CellSmall A) (hB : CellSmall B) (a : A ⟶ space.{u}) :
    ∃ b : B ⟶ space.{u}, i ≫ b = a := by
  let p := pullback.fst a display
  have s : HasCode p ∧ Local p := (recognize _).mp
    ⟨_,_,(IsPullback.of_hasPullback a display).flip⟩
  obtain ⟨E,k,r,t,hr,h⟩ := transfer i hA hB
    (IsPullback.of_hasPullback (L.map p) (across i)) s.1 s.2
  obtain ⟨sr,fr⟩ := (recognized _).mp hr
  have v := (IsPullback.of_hasPullback a display).flip.paste_horiz
    (IsPullback.of_hasPullback forget.{u} generic).flip
  obtain ⟨b,u,l,e,_⟩ := Universe.relative t v sr
  obtain ⟨c,e',_⟩ := extension l h i a e.symm
  exact ⟨c,e'⟩

end Codes
end Reflect
end RSTT.Triangulated
