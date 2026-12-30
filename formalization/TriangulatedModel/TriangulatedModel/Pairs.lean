import TriangulatedModel.Functions

/-! # Dependent sums in the split comprehension model -/
open CategoryTheory Limits TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context.Family
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {Γ Δ : Cubes.{u}} (A : Family Γ) (C : Family A.total)

def pack (a : A.Value) (b : (C.pull (A.graph a)).Value) : (A.sigma C).Value :=
  ⟨pullback.lift (A.graph a ≫ A.input C) b.val
    (by rw [Category.assoc,input_read]; exact b.2.symm),by
    change _ ≫ Display.output A.d C.d ≫ Display.input A.d C.d = A.encode C
    rw [Display.output,pullback.lift_fst_assoc,Category.assoc,input_fst,graph_projection_assoc]⟩

@[reassoc] theorem pack_input (a : A.Value) (b : (C.pull (A.graph a)).Value) :
    (A.pack C a b).val ≫ Display.output A.d C.d = A.graph a ≫ A.input C :=
  pullback.lift_fst _ _ _

@[reassoc] theorem pack_result (a : A.Value) (b : (C.pull (A.graph a)).Value) :
    (A.pack C a b).val ≫ Display.result A.d C.d = b.val := pullback.lift_snd _ _ _

variable (s : (A.sigma C).Value)

@[reassoc] theorem sum_over :
    s.val ≫ Display.output A.d C.d ≫ Display.input A.d C.d = A.encode C := s.2

def first : A.Value :=
  ⟨s.val ≫ Display.output A.d C.d ≫ Display.coord A.d C.d,by
    have e : Display.coord A.d C.d ≫ A.d.p = Display.input A.d C.d ≫ Display.base A.d C.d :=
      pullback.condition.symm
    rw [Category.assoc,Category.assoc,e,sum_over_assoc,encode_base]⟩

theorem first_input : A.graph (A.first C s) ≫ A.input C = s.val ≫ Display.output A.d C.d := by
  apply pullback.hom_ext
  · change _ ≫ Display.input A.d C.d = _ ≫ Display.input A.d C.d
    rw [Category.assoc,input_fst,graph_projection_assoc,Category.assoc,sum_over]
  · change _ ≫ Display.coord A.d C.d = _ ≫ Display.coord A.d C.d
    rw [Category.assoc,input_snd,graph_coord,Category.assoc]
    rfl

def second : (C.pull (A.graph (A.first C s))).Value :=
  ⟨s.val ≫ Display.result A.d C.d,by
    have e : Display.result A.d C.d ≫ C.d.p = Display.output A.d C.d ≫ Display.read A.d C.d :=
      pullback.condition.symm
    change _ ≫ C.d.p = A.graph (A.first C s) ≫ C.name
    rw [Category.assoc,e,← Category.assoc,← first_input,Category.assoc,input_read]⟩

theorem first_beta (a : A.Value) (b : (C.pull (A.graph a)).Value) :
    A.first C (A.pack C a b) = a := by
  apply Subtype.ext
  dsimp only [first]
  rw [pack_input_assoc,input_snd,graph_coord]

theorem second_beta (a : A.Value) (b : (C.pull (A.graph a)).Value) :
    (A.second C (A.pack C a b)).val = b.val := A.pack_result C a b

theorem sum_eta : A.pack C (A.first C s) (A.second C s) = s := by
  apply Subtype.ext
  apply pullback.hom_ext (f := Display.read A.d C.d) (g := C.d.p)
  · exact (A.pack_input C _ _).trans (A.first_input C s)
  · exact A.pack_result C _ _

def sumChange (g : Δ ⟶ Γ) : ((A.pull g).sigma (C.pull (A.lift g))).Value :=
  ⟨g ≫ s.val,by
    change (g ≫ s.val) ≫ (A.sigma C).d.p = (A.pull g).encode (C.pull (A.lift g))
    rw [Category.assoc,s.2,encode_pull]; rfl⟩

theorem first_pull (g : Δ ⟶ Γ) :
    (A.pull g).first (C.pull (A.lift g)) (A.sumChange C s g) = substitute (A.first C s) g :=
  Subtype.ext (Category.assoc g s.val (Display.output A.d C.d ≫ Display.coord A.d C.d))

theorem second_pull (g : Δ ⟶ Γ) :
    ((A.pull g).second (C.pull (A.lift g)) (A.sumChange C s g)).val =
      g ≫ (A.second C s).val := Category.assoc g s.val (Display.result A.d C.d)

def secondChange (a : A.Value) (b : (C.pull (A.graph a)).Value) (g : Δ ⟶ Γ) :
    ((C.pull (A.lift g)).pull ((A.pull g).graph (substitute a g))).Value :=
  ⟨g ≫ b.val,by
    change (g ≫ b.val) ≫ C.d.p = _ ≫ A.lift g ≫ C.name
    have h : b.val ≫ C.d.p = A.graph a ≫ C.name := b.2
    rw [Category.assoc,h,← Category.assoc _ (A.lift g),graph_lift,Category.assoc]⟩

theorem pack_pull (a : A.Value) (b : (C.pull (A.graph a)).Value) (g : Δ ⟶ Γ) :
    (A.pull g).pack (C.pull (A.lift g)) (substitute a g) (A.secondChange C a b g) =
      A.sumChange C (A.pack C a b) g := by
  apply Subtype.ext
  apply pullback.hom_ext (f := Display.read A.d C.d) (g := C.d.p)
  · refine ((A.pull g).pack_input _ _ _).trans ?_
    change _ ≫ (A.pull g).input (C.pull (A.lift g)) =
      (g ≫ (A.pack C a b).val) ≫ Display.output A.d C.d
    rw [input_pull,← Category.assoc,graph_lift,Category.assoc,Category.assoc,pack_input]
  · refine ((A.pull g).pack_result _ _ _).trans ?_
    exact (congrArg (g ≫ ·) (A.pack_result C a b).symm).trans (Category.assoc _ _ _).symm

end RSTT.Triangulated.Context.Family
