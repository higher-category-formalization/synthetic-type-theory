import TriangulatedModel.Pairs

/-!
# The dependent sum telescope

The total space of the sum is isomorphic over the context to the
successive extensions. This permits a dependent split rule with the
motive over the sum, including its substitution law.
-/
open CategoryTheory Limits TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context.Family
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {Γ Δ : Cubes.{u}} (A : Family Γ) (C : Family A.total)

def packAll : C.total ⟶ pullback (Display.read A.d C.d) C.d.p :=
  pullback.lift (C.projection ≫ A.input C) C.coord
    (by rw [Category.assoc,input_read]; exact C.square.w.symm)

def packMap : C.total ⟶ (A.sigma C).total :=
  pullback.lift (C.projection ≫ A.projection) (A.packAll C) (by
    change (_ ≫ _) ≫ A.encode C = _ ≫ Display.output A.d C.d ≫ Display.input A.d C.d
    have e : A.packAll C ≫ Display.output A.d C.d = _ := pullback.lift_fst _ _ _
    rw [← Category.assoc (A.packAll C),e,Category.assoc,Category.assoc,input_fst])

@[reassoc] theorem packMap_proj :
    A.packMap C ≫ (A.sigma C).projection = C.projection ≫ A.projection :=
  pullback.lift_fst _ _ _

@[reassoc] theorem packMap_fst :
    A.packMap C ≫ (A.sigma C).coord ≫ Display.output A.d C.d = C.projection ≫ A.input C := by
  have h : A.packMap C ≫ (A.sigma C).coord = A.packAll C := pullback.lift_snd _ _ _
  rw [← Category.assoc,h]
  exact pullback.lift_fst _ _ _

@[reassoc] theorem packMap_snd :
    A.packMap C ≫ (A.sigma C).coord ≫ Display.result A.d C.d = C.coord := by
  have h : A.packMap C ≫ (A.sigma C).coord = A.packAll C := pullback.lift_snd _ _ _
  rw [← Category.assoc,h]
  exact pullback.lift_snd _ _ _

def firstMap : (A.sigma C).total ⟶ A.total :=
  (A.input_square C).lift ((A.sigma C).coord ≫ Display.output A.d C.d)
    (A.sigma C).projection ((Category.assoc _ _ _).trans (A.sigma C).square.w)

@[reassoc] theorem firstMap_fst :
    A.firstMap C ≫ A.input C = (A.sigma C).coord ≫ Display.output A.d C.d :=
  (A.input_square C).lift_fst _ _ _

@[reassoc] theorem firstMap_proj :
    A.firstMap C ≫ A.projection = (A.sigma C).projection :=
  (A.input_square C).lift_snd _ _ _

def unpackMap : (A.sigma C).total ⟶ C.total :=
  pullback.lift (A.firstMap C) ((A.sigma C).coord ≫ Display.result A.d C.d) (by
    have e : Display.result A.d C.d ≫ C.d.p = Display.output A.d C.d ≫ Display.read A.d C.d :=
      pullback.condition.symm
    rw [Category.assoc,e,← Category.assoc _ (Display.output _ _),← firstMap_fst,Category.assoc,input_read])

@[reassoc] theorem unpackMap_proj :
    A.unpackMap C ≫ C.projection = A.firstMap C := pullback.lift_fst _ _ _

@[reassoc] theorem unpackMap_snd :
    A.unpackMap C ≫ C.coord = (A.sigma C).coord ≫ Display.result A.d C.d := pullback.lift_snd _ _ _

@[reassoc] theorem pack_unpack : A.packMap C ≫ A.unpackMap C = 𝟙 _ := by
  apply C.square.hom_ext
  · rw [Category.assoc,unpackMap_snd,packMap_snd,Category.id_comp]
  · rw [Category.assoc,unpackMap_proj,Category.id_comp]
    apply (A.input_square C).hom_ext
    · rw [Category.assoc,firstMap_fst,packMap_fst]
    · rw [Category.assoc,firstMap_proj,packMap_proj]

theorem sum_ext {X : Cubes.{u}} {f g : X ⟶ (A.sigma C).total}
    (h : f ≫ (A.sigma C).projection = g ≫ (A.sigma C).projection)
    (i : f ≫ (A.sigma C).coord ≫ Display.output A.d C.d =
      g ≫ (A.sigma C).coord ≫ Display.output A.d C.d)
    (j : f ≫ (A.sigma C).coord ≫ Display.result A.d C.d =
      g ≫ (A.sigma C).coord ≫ Display.result A.d C.d) : f = g := by
  apply (A.sigma C).square.hom_ext _ h
  apply pullback.hom_ext (f := Display.read A.d C.d) (g := C.d.p)
  · exact (Category.assoc _ _ _).trans (i.trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans (j.trans (Category.assoc _ _ _).symm)

@[reassoc] theorem unpack_pack : A.unpackMap C ≫ A.packMap C = 𝟙 _ := by
  apply A.sum_ext C
  · rw [Category.assoc,packMap_proj,unpackMap_proj_assoc,firstMap_proj,Category.id_comp]
  · rw [Category.assoc,packMap_fst,unpackMap_proj_assoc,firstMap_fst,Category.id_comp]
  · rw [Category.assoc,packMap_snd,unpackMap_snd,Category.id_comp]

def splitIso : C.total ≅ (A.sigma C).total :=
  ⟨A.packMap C,A.unpackMap C,A.pack_unpack C,A.unpack_pack C⟩

def split (M : Family (A.sigma C).total) (d : (M.pull (A.packMap C)).Value) : M.Value :=
  ⟨A.unpackMap C ≫ d.val,by
    have w : d.val ≫ M.d.p = A.packMap C ≫ M.name := d.2
    rw [Category.assoc,w,unpack_pack_assoc]⟩

theorem split_beta (M : Family (A.sigma C).total) (d : (M.pull (A.packMap C)).Value) :
    substitute (A.split C M d) (A.packMap C) = d :=
  Subtype.ext (A.pack_unpack_assoc C d.val)

theorem split_eta (M : Family (A.sigma C).total) (t : M.Value) :
    A.split C M (substitute t (A.packMap C)) = t :=
  Subtype.ext (A.unpack_pack_assoc C t.val)

end RSTT.Triangulated.Context.Family
