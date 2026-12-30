import TriangulatedModel.SigmaSplit

/-! # Split applied to a pair and under substitutions -/
open CategoryTheory Limits TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context.Family
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {Γ Δ : Cubes.{u}} (A : Family Γ) (C : Family A.total)
    (M : Family (A.sigma C).total) (d : (M.pull (A.packMap C)).Value)

theorem pair_packMap (a : A.Value) (b : (C.pull (A.graph a)).Value) :
    C.pair (A.graph a) b ≫ A.packMap C = (A.sigma C).graph (A.pack C a b) := by
  apply A.sum_ext C
  · rw [Category.assoc,packMap_proj,pair_projection_assoc,graph_projection,graph_projection]
  · rw [Category.assoc,packMap_fst,pair_projection_assoc,graph_coord_assoc,pack_input]
  · rw [Category.assoc,packMap_snd,pair_coord,graph_coord_assoc,pack_result]

def splitAt (s : (A.sigma C).Value) : (M.pull ((A.sigma C).graph s)).Value :=
  substitute (A.split C M d) ((A.sigma C).graph s)

theorem splitAt_beta (a : A.Value) (b : (C.pull (A.graph a)).Value) :
    (A.splitAt C M d (A.pack C a b)).val = C.pair (A.graph a) b ≫ d.val := by
  change (A.sigma C).graph (A.pack C a b) ≫ A.unpackMap C ≫ d.val = _
  rw [← pair_packMap,Category.assoc,pack_unpack_assoc]

variable (f : Δ ⟶ Γ)

abbrev newSum := (A.pull f).sigma (C.pull (A.lift f))

def sumLift : (A.newSum C f).total ⟶ (A.sigma C).total :=
  pullback.lift ((A.newSum C f).projection ≫ f) (A.newSum C f).coord (by
    change (_ ≫ _) ≫ A.encode C = _
    rw [Category.assoc,← encode_pull]
    exact (A.newSum C f).square.w.symm)

@[reassoc] theorem sumLift_proj :
    A.sumLift C f ≫ (A.sigma C).projection = (A.newSum C f).projection ≫ f :=
  pullback.lift_fst _ _ _
@[reassoc] theorem sumLift_coord :
    A.sumLift C f ≫ (A.sigma C).coord = (A.newSum C f).coord :=
  pullback.lift_snd _ _ _

@[reassoc] theorem packMap_lift :
    (A.pull f).packMap (C.pull (A.lift f)) ≫ A.sumLift C f =
      C.lift (A.lift f) ≫ A.packMap C := by
  apply A.sum_ext C
  · rw [Category.assoc,sumLift_proj,Category.assoc,packMap_proj,lift_projection_assoc,
      lift_projection]
    exact ((A.pull f).packMap_proj_assoc (C.pull (A.lift f)) _)
  · rw [Category.assoc,sumLift_coord_assoc,Category.assoc,packMap_fst,lift_projection_assoc]
    have e := (A.pull f).packMap_fst (C.pull (A.lift f))
    rw [input_pull] at e
    exact e
  · rw [Category.assoc,sumLift_coord_assoc,Category.assoc,packMap_snd,lift_coord]
    exact (A.pull f).packMap_snd (C.pull (A.lift f))

@[reassoc] theorem unpackMap_lift :
    (A.pull f).unpackMap (C.pull (A.lift f)) ≫ C.lift (A.lift f) =
      A.sumLift C f ≫ A.unpackMap C := by
  apply (cancel_epi ((A.pull f).splitIso (C.pull (A.lift f))).hom).mp
  change (A.pull f).packMap _ ≫ _ = (A.pull f).packMap _ ≫ _
  rw [pack_unpack_assoc,packMap_lift_assoc,pack_unpack,Category.comp_id]

def splitCase :
    ((M.pull (A.sumLift C f)).pull ((A.pull f).packMap (C.pull (A.lift f)))).Value :=
  ⟨C.lift (A.lift f) ≫ d.val,by
    have w : d.val ≫ M.d.p = A.packMap C ≫ M.name := d.2
    change (_ ≫ _) ≫ M.d.p = _ ≫ A.sumLift C f ≫ M.name
    rw [Category.assoc,w,packMap_lift_assoc]⟩

theorem split_pull :
    (A.pull f).split (C.pull (A.lift f)) (M.pull (A.sumLift C f)) (A.splitCase C M d f) =
      substitute (A.split C M d) (A.sumLift C f) :=
  Subtype.ext (A.unpackMap_lift_assoc C f d.val)

theorem splitAt_pull (s : (A.sigma C).Value) :
    ((A.pull f).splitAt (C.pull (A.lift f)) (M.pull (A.sumLift C f))
      (A.splitCase C M d f) (A.sumChange C s f)).val =
      f ≫ (A.splitAt C M d s).val := by
  have h : (A.newSum C f).graph (A.sumChange C s f) ≫ A.sumLift C f =
      f ≫ (A.sigma C).graph s := by
    apply (A.sigma C).square.hom_ext
    · rw [Category.assoc,sumLift_coord,graph_coord,Category.assoc,graph_coord]; rfl
    · rw [Category.assoc,sumLift_proj,graph_projection_assoc,
        Category.assoc,graph_projection,Category.comp_id]
  rw [splitAt,split_pull]
  change (A.newSum C f).graph (A.sumChange C s f) ≫ A.sumLift C f ≫ (A.split C M d).val =
    f ≫ (A.sigma C).graph s ≫ (A.split C M d).val
  rw [← Category.assoc,h,Category.assoc]

end RSTT.Triangulated.Context.Family
