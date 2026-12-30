import Reedy.Power

/-!
# The Leibniz cotensor and its pullbacks

We use the actual parameter object of the split display for the corner
of the square. The two projections are compared independently. The
change of exponential presentation acts on the source by expIso.
-/
open CategoryTheory Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
open Double
universe u

open RSTT.Simplicial.Families MonoidalCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Limits Families.Extension
variable {K L : Space.{0}} {E P W V : Double.{u}}

theorem context (p : Hom E P) (a : Hom W P) :
    IsPullback (map (Sec.var p a).map) (map (Sec.drop p a)) (map p) (map a) := by
  have c : map (Sec.var p a).map ≫ map p = map (Sec.drop p a) ≫ map a :=
    congrArg map (Sec.var p a).lies
  refine ⟨⟨c⟩, ⟨PullbackCone.IsLimit.mk _ (fun s =>
      express (Sec.extend (extract s.snd) ⟨extract s.fst, ?_⟩)) ?_ ?_ ?_⟩⟩
  · exact congrArg extract s.condition
  · intro s; ext i j z; rfl
  · intro s; ext i j z; rfl
  · intro s l h k
    ext i j z
    apply Subtype.ext
    have hk := congrArg (fun f : s.pt ⟶ obj W => (f.app i).app j z) k
    have hh := congrArg (fun f : s.pt ⟶ obj E => (f.app i).app j z) h
    exact Prod.ext hk hh

def corner (i : Map K L) (p : Hom E P) :
    MonoidalClosed.internalHom.PullbackObjObj (verticallyDiscrete.map (weight i)) (map p) where
  pt := obj (Parameters (horizontal i) p)
  fst := map (Sec.var (postAt (horiz K) p) (restrict (horizontal i) P)).map ≫ (expIso K E).hom
  snd := map (Sec.drop (postAt (horiz K) p) (restrict (horizontal i) P)) ≫ (expIso L P).hom
  isPullback := (context (postAt (horiz K) p) (restrict (horizontal i) P)).of_iso
    (CategoryTheory.Iso.refl _) (expIso K E) (expIso L P) (expIso K P)
    (by rw [CategoryTheory.Iso.refl_hom, Category.id_comp])
    (by rw [CategoryTheory.Iso.refl_hom, Category.id_comp]) (exp_post K p) (exp_pre i P)
  π := (expIso L E).inv ≫ map (display (horizontal i) p)
  π_fst := by
    rw [Category.assoc, ← Category.assoc (map _)]
    change (expIso L E).inv ≫ map (restrict (horizontal i) E) ≫ (expIso K E).hom = _
    rw [exp_pre, CategoryTheory.Iso.inv_hom_id_assoc]
    rfl
  π_snd := by
    rw [Category.assoc, ← Category.assoc (map _)]
    change (expIso L E).inv ≫ map (postAt (horiz L) p) ≫ (expIso L P).hom = _
    rw [exp_post, CategoryTheory.Iso.inv_hom_id_assoc]
    rfl

def displayIso (i : Map K L) (p : Hom E P) :
    CategoryTheory.Arrow.mk (map (display (horizontal i) p)) ≅
      CategoryTheory.Arrow.mk (corner i p).π :=
  CategoryTheory.Arrow.isoMk (expIso L E) (CategoryTheory.Iso.refl _) (by
    change (expIso L E).hom ≫ (expIso L E).inv ≫ _ = _ ≫ 𝟙 _
    rw [CategoryTheory.Iso.hom_inv_id_assoc, Category.comp_id]; rfl)

theorem display_fibration (i : Map K L) (p : Hom E P)
    (hi : ∀ {n} (x y : K.level n), i.app x = i.app y → x = y)
    (hp : IsReedyFibration (map p)) :
    IsReedyFibration (map (display (horizontal i) p)) := by
  have hm : Mono (weight.{u} i) := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro j
    apply (mono_iff_injective _).mpr
    intro x y h
    have he := congrArg ULift.down h
    exact ULift.ext (hi x.down y.down he)
  have h := isReedyFibration_verticallyDiscreteLeibnizCotensor (weight i) hp (corner i p)
  rw [isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp] at h ⊢
  exact (MorphismProperty.arrow_mk_iso_iff _ (displayIso i p)).mpr h

theorem shape_fibration {I : Cube sig} {D F : Shape I} (i : Shape.Inclusion theory D F)
    (p : Hom E P) (hp : IsReedyFibration (map p)) :
    IsReedyFibration (map (display (horizontal (inclusion i)) p)) :=
  display_fibration _ p (fun _ _ h => by
    have hv := congrArg Subtype.val h
    exact Subtype.ext hv) hp

theorem pull_fibration (p : Hom E P) (a : Hom W P)
    (hp : IsReedyFibration (map p)) :
    IsReedyFibration (map (Sec.drop p a)) := by
  rw [isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp] at hp ⊢
  exact reedyGeneratingTrivialCofibrations.rlp.of_isPullback (context p a) hp

/-- The chosen context extension, including its boundary, is a Reedy
fibration. Replacing the name by a composite gives the same theorem in
each context. -/
theorem extension {I : Cube sig} {D F : Shape I} {i : Shape.Inclusion theory D F}
    {p : Hom E P} (hp : IsReedyFibration (map p))
    {a : Hom (prod W (horiz (shape F))) P}
    (b : Sec p (a.comp (base W (horizontal (inclusion i))))) :
    IsReedyFibration (map (Sec.drop (display (horizontal (inclusion i)) p)
      (name (i := horizontal (inclusion i)) b))) :=
  pull_fibration _ _ (shape_fibration i p hp)

end
end RSTT.Simplicial.Transfer.Reedy
