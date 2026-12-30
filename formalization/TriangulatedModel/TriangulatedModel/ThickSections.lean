import TriangulatedModel.ThickApplication

/-! Relative lifting spaces for a dependent target. Every parameter
K → B^X is allowed, including the full family of maps. -/

open CategoryTheory Limits MonoidalClosed
namespace RSTT.IntervalSite.Sections
noncomputable section
universe v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]
    [HasPullbacks C]
variable {K X Y W E B : C} (p : E ⟶ B)

abbrev object (a : K ⟶ (ihom X).obj B) := pullback ((ihom X).map p) a
abbrev sectionMap (a : K ⟶ (ihom X).obj B) := pullback.fst ((ihom X).map p) a
abbrev parameter (a : K ⟶ (ihom X).obj B) := pullback.snd ((ihom X).map p) a

def restrict (m : Y ⟶ X) (a : K ⟶ (ihom X).obj B) (b : K ⟶ (ihom Y).obj B)
    (e : a ≫ (pre m).app B = b) : object p a ⟶ object p b :=
  pullback.lift (sectionMap p a ≫ (pre m).app E) (parameter p a) (by
    rw [Category.assoc,pre_comm_ihom_map,← Category.assoc]
    exact ((congrArg (· ≫ (pre m).app B) pullback.condition).trans
      (Category.assoc _ _ _)).trans (congrArg (parameter p a ≫ ·) e))

variable {p : E ⟶ B}
variable {a : K ⟶ (ihom X).obj B} {b : K ⟶ (ihom Y).obj B} {c : K ⟶ (ihom W).obj B}

theorem comp {m : Y ⟶ X} {n : W ⟶ Y} {k : W ⟶ X}
    (e : a ≫ (pre m).app B = b) (f : b ≫ (pre n).app B = c)
    (g : a ≫ (pre k).app B = c) (w : n ≫ m = k) :
    restrict p m a b e ≫ restrict p n b c f = restrict p k a c g := by
  subst k
  apply pullback.hom_ext
  · simp only [restrict,Category.assoc,pullback.lift_fst,pullback.lift_fst_assoc,
      pre_map,NatTrans.comp_app]
  · simp only [restrict,Category.assoc,pullback.lift_snd]

theorem identity (e : a ≫ (pre (𝟙 X)).app B = a) :
    restrict p (𝟙 X) a a e = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [restrict,pullback.lift_fst,pre_id,NatTrans.id_app,Category.comp_id,Category.id_comp]
  · simp only [restrict,pullback.lift_snd,Category.id_comp]

theorem iso {m : Y ⟶ X} [IsIso m] (e : a ≫ (pre m).app B = b) :
    IsIso (restrict p m a b e) := by
  have r : b ≫ (pre (inv m)).app B = a := by
    rw [← e,Category.assoc,← NatTrans.comp_app,← pre_map,IsIso.inv_hom_id,pre_id,
      NatTrans.id_app,Category.comp_id]
  have u (a : K ⟶ (ihom X).obj B) : a ≫ (pre (𝟙 X)).app B = a := by simp [pre_id]
  have v (b : K ⟶ (ihom Y).obj B) : b ≫ (pre (𝟙 Y)).app B = b := by simp [pre_id]
  exact ⟨restrict p (inv m) b a r,
    (comp e r (u a) (IsIso.inv_hom_id _)).trans (identity _),
    (comp r e (v b) (IsIso.hom_inv_id _)).trans (identity _)⟩

theorem iso_of_pre {m : Y ⟶ X} [IsIso ((pre m).app E)] [Mono ((pre m).app B)]
    (e : a ≫ (pre m).app B = b) : IsIso (restrict p m a b e) := by
  have h : (sectionMap p b ≫ inv ((pre m).app E)) ≫ (ihom X).map p = parameter p b ≫ a := by
    apply (cancel_mono ((pre m).app B)).mp
    rw [Category.assoc (sectionMap p b ≫ _),← pre_comm_ihom_map,Category.assoc,
      IsIso.inv_hom_id_assoc,Category.assoc _ a,e]
    exact pullback.condition
  refine ⟨pullback.lift _ _ h,?_,?_⟩
  · apply pullback.hom_ext
    · simp only [restrict,sectionMap,Category.assoc,pullback.lift_fst,pullback.lift_fst_assoc,
        IsIso.hom_inv_id,Category.id_comp,Category.comp_id]
    · simp only [restrict,parameter,Category.assoc,pullback.lift_snd,Category.id_comp]
  · apply pullback.hom_ext
    · simp only [restrict,sectionMap,Category.assoc,pullback.lift_fst,pullback.lift_fst_assoc,
        IsIso.inv_hom_id,Category.id_comp,Category.comp_id]
    · simp only [restrict,parameter,Category.assoc,pullback.lift_snd,Category.id_comp]

end
end RSTT.IntervalSite.Sections
