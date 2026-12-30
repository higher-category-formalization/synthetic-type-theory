import TriangulatedModel.Parameters

/-! # Functions in the split comprehension model

Transposition in the universal display gives lambda abstraction.
Applying at the newest variable recovers the open body and determines
the function. The equations use the actual classifying maps.
-/
open CategoryTheory Limits TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context.Family
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {Γ Δ : Cubes.{u}} (A : Family Γ) (C : Family A.total)

abbrev evaluate := Products.ev (Display.input A.d C.d) (Display.output A.d C.d)

abbrev graphSpace := pullback (A.pi C).d.p (Display.input A.d C.d)

def plug (f : (A.pi C).Value) : A.total ⟶ A.graphSpace C :=
  pullback.lift (A.projection ≫ f.val) (A.input C) (by
    rw [Category.assoc,f.2]; exact (A.input_fst C).symm)

@[reassoc] theorem plug_fst (f : (A.pi C).Value) :
    A.plug C f ≫ pullback.fst _ _ = A.projection ≫ f.val := pullback.lift_fst _ _ _

@[reassoc] theorem plug_snd (f : (A.pi C).Value) :
    A.plug C f ≫ pullback.snd _ _ = A.input C := pullback.lift_snd _ _ _

@[reassoc] theorem plug_over (f : (A.pi C).Value) :
    A.plug C f ≫ A.evaluate C ≫ Display.output A.d C.d = A.input C := by
  rw [evaluate,Products.ev_over]
  exact A.plug_snd C f

def body (f : (A.pi C).Value) : C.Value :=
  ⟨A.plug C f ≫ A.evaluate C ≫ Display.result A.d C.d,by
    have eq : Display.result A.d C.d ≫ C.d.p = Display.output A.d C.d ≫ Display.read A.d C.d :=
      pullback.condition.symm
    rw [Category.assoc,Category.assoc,eq,plug_over_assoc,input_read]⟩

def output (a : C.Value) : A.total ⟶ pullback (Display.read A.d C.d) C.d.p :=
  pullback.lift (A.input C) a.val ((A.input_read C).trans a.2.symm)

@[reassoc] theorem output_fst (a : C.Value) :
    A.output C a ≫ Display.output A.d C.d = A.input C := pullback.lift_fst _ _ _

@[reassoc] theorem output_snd (a : C.Value) :
    A.output C a ≫ Display.result A.d C.d = a.val := pullback.lift_snd _ _ _

theorem transpose (a : C.Value) :
    ∃! f : (A.pi C).Value, A.body C f = a := by
  obtain ⟨g,⟨h,k,k₁,k₂,k₃⟩,uniq⟩ := Products.universal _ _ (A.input_square C)
    (A.output C a) (A.output_fst C a)
  let f : (A.pi C).Value := ⟨g,h⟩
  have e : A.plug C f = k :=
    pullback.hom_ext ((A.plug_fst C f).trans k₁.symm) ((A.plug_snd C f).trans k₂.symm)
  refine ⟨f,?_,?_⟩
  · apply Subtype.ext
    change A.plug C f ≫ A.evaluate C ≫ Display.result A.d C.d = _
    rw [← Category.assoc,e,show k ≫ A.evaluate C = _ from k₃,output_snd]
  · intro v he
    apply Subtype.ext
    refine uniq v.val ⟨v.2,A.plug C v,A.plug_fst C v,A.plug_snd C v,?_⟩
    apply pullback.hom_ext
    · change (_ ≫ _) ≫ Display.output A.d C.d = _ ≫ Display.output A.d C.d
      rw [Category.assoc,output_fst]
      exact A.plug_over C v
    · rw [Category.assoc]
      exact (congrArg Subtype.val he).trans (A.output_snd C a).symm

def lam (a : C.Value) : (A.pi C).Value := (A.transpose C a).exists.choose

theorem beta (a : C.Value) : A.body C (A.lam C a) = a := (A.transpose C a).exists.choose_spec

theorem eta (f : (A.pi C).Value) : A.lam C (A.body C f) = f :=
  (A.transpose C (A.body C f)).unique (A.beta C _) rfl

def app (f : (A.pi C).Value) (a : A.Value) : (C.pull (A.graph a)).Value :=
  substitute (A.body C f) (A.graph a)

theorem app_beta (t : C.Value) (a : A.Value) :
    A.app C (A.lam C t) a = substitute t (A.graph a) := by
  rw [app,beta]

def change (f : (A.pi C).Value) (g : Δ ⟶ Γ) :
    ((A.pull g).pi (C.pull (A.lift g))).Value :=
  ⟨g ≫ f.val,by
    change (g ≫ f.val) ≫ (A.pi C).d.p = (A.pull g).encode (C.pull (A.lift g))
    rw [Category.assoc,f.2,encode_pull]; rfl⟩

theorem plug_change (f : (A.pi C).Value) (g : Δ ⟶ Γ) :
    (A.pull g).plug (C.pull (A.lift g)) (A.change C f g) = A.lift g ≫ A.plug C f := by
  apply pullback.hom_ext
  · rw [plug_fst,Category.assoc]
    exact (A.lift_projection_assoc g f.val).symm.trans
      (congrArg (A.lift g ≫ ·) (A.plug_fst C f).symm)
  · rw [plug_snd,input_pull,Category.assoc]
    exact congrArg (A.lift g ≫ ·) (A.plug_snd C f).symm

theorem body_change (f : (A.pi C).Value) (g : Δ ⟶ Γ) :
    (A.pull g).body (C.pull (A.lift g)) (A.change C f g) =
      substitute (A.body C f) (A.lift g) := by
  apply Subtype.ext
  dsimp only [body,substitute]
  rw [plug_change,Category.assoc]
  rfl

theorem lam_pull (t : C.Value) (g : Δ ⟶ Γ) :
    (A.pull g).lam (C.pull (A.lift g)) (substitute t (A.lift g)) = A.change C (A.lam C t) g :=
  ((A.pull g).transpose _ _).unique ((A.pull g).beta _ _)
    ((A.body_change C _ _).trans (congrArg (substitute · (A.lift g)) (A.beta C t)))

theorem app_pull (f : (A.pi C).Value) (a : A.Value) (g : Δ ⟶ Γ) :
    ((A.pull g).app (C.pull (A.lift g)) (A.change C f g) (substitute a g)).val =
      g ≫ (A.app C f a).val := by
  rw [app,body_change]
  change (A.pull g).graph (substitute a g) ≫ A.lift g ≫ (A.body C f).val = g ≫ A.graph a ≫ (A.body C f).val
  rw [← Category.assoc,graph_lift,Category.assoc]

end RSTT.Triangulated.Context.Family
