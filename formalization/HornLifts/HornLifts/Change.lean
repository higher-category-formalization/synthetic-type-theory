import HornLifts.Families

/-! # Pullback of dependent choices -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts
open RSTT.Grothendieck.Dual
set_option backward.isDefEq.respectTransparency false

variable {X Y S B T U : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ B} {a : X ⟶ Y} {b : S ⟶ B}

def along (h : IsPullback a p q b) (r : Request p T) : Request q T where
  base := r.base ≫ b
  target := r.target ≫ a
  endpoint := by rw [← Category.assoc, r.endpoint, Category.assoc, Category.assoc, h.w]

theorem along_pre (h : IsPullback a p q b) (r : Request p T) (k : U ⟶ T) :
    along h (r.pre k) = (along h r).pre k := by simp [along, Request.pre]

def descend [InnerFibration p] [InnerFibration q] (h : IsPullback a p q b)
    {r : Request p T} (s : Section (along h r)) : Section r where
  hom := h.lift s.hom r.base s.over
  over := h.lift_snd _ _ _
  target := by
    apply h.hom_ext
    · rw [Category.assoc, h.lift_fst, s.target]
      rfl
    · rw [Category.assoc, h.lift_snd, r.endpoint]
  contracts t := by
    rw [local_iff, isLocallyCartesianEdge_iff_of_isPullback h, Category.assoc,
      h.lift_fst, ← local_iff]
    exact s.contracts _

def Choices.pull [InnerFibration p] [InnerFibration q] (h : IsPullback a p q b)
    (c : Choices q) : Choices p where
  choose r := descend h (c.choose (along h r))
  natural r k := by
    apply Section.ext
    apply h.hom_ext
    · simp only [descend, Section.pre, Category.assoc, h.lift_fst]
      rw [along_pre, c.natural]
      rfl
    · simp only [descend, Section.pre, Category.assoc, h.lift_snd]
      rfl

theorem Choices.pull_eval [InnerFibration p] [InnerFibration q] (h : IsPullback a p q b)
    (c : Choices q) (r : Request p T) :
    ((c.pull h).choose r).hom ≫ a = (c.choose (along h r)).hom :=
  h.lift_fst _ _ _

@[ext] theorem Choices.ext {c d : Choices p}
    (h : ∀ {T} (r : Request p T), (c.choose r).hom = (d.choose r).hom) : c = d := by
  cases c
  cases d
  congr 1
  funext T r
  exact Section.ext (h r)

theorem Choices.pull_twice [InnerFibration p] [InnerFibration q]
    {a' : Y ⟶ X} {b' : B ⟶ S} (h : IsPullback a p q b) (k : IsPullback a' q p b')
    (hx : a ≫ a' = 𝟙 _) (hs : b ≫ b' = 𝟙 _) (c : Choices p) :
    (c.pull k).pull h = c := by
  apply Choices.ext
  intro T r
  have e : along k (along h r) = r := by simp [along, hx, hs]
  have t := congrArg (· ≫ a') (Choices.pull_eval h (c.pull k) r)
  rw [Category.assoc, hx, Category.comp_id, Choices.pull_eval, e] at t
  exact t

def Choices.change [InnerFibration p] [InnerFibration q] (i : X ≅ Y) (j : S ≅ B)
    (w : i.hom ≫ q = p ≫ j.hom) : Choices q ≃ Choices p :=
  let h := IsPullback.of_horiz_isIso (show CommSq i.hom p q j.hom from ⟨w⟩)
  let k := IsPullback.of_horiz_isIso (show CommSq i.inv q p j.inv from ⟨by
    rw [← cancel_mono j.hom, Category.assoc, ← w, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]⟩)
  ⟨pull h, pull k, pull_twice k h i.inv_hom_id j.inv_hom_id, pull_twice h k i.hom_inv_id j.hom_inv_id⟩

end RSTT.Grothendieck.HornLifts
