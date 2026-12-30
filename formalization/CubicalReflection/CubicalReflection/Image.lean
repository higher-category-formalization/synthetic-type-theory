import CubicalReflection.Combined

/-! Restrict an accepted subobject to simplicial spaces. Monomorphisms
allow pointwise lifts to assemble without choices of higher coherence. -/
open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace TinyInterval.Derived
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local instance kanForImage : ModelCategory SSet.{u} := kanQuillenModelCategory

/-- The left Kan extension is used only for mapping *out of* simplicial
parameters. A right extension need not have the same effect. -/
abbrev generate : Simplices.{u} ⥤ Cubes.{u} := Shape.incl.op.lan
abbrev generated : generate.{u} ⊣ restrict := Shape.incl.op.lanAdjunction SSet.{u}

/-- For a monic display the relative lifts are unique and hence natural. -/
theorem mono_fibration {I : Type} [SmallCategory I] {A B : I ⥤ SSet.{u}}
    (p : A ⟶ B) [Mono p] (h : ∀ i, Fibration (p.app i)) : Fibration p := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro X Y j hj
  change cofibrations _ j ∧ weakEquivalences _ j at hj
  rw [(classes I).cof, (classes I).weak] at hj
  have hl (i : I) : HasLiftingProperty (j.app i) (p.app i) :=
    MorphismProperty.hasLiftingProperty_of_wfs _ _
      (show trivialCofibrations _ _ from ⟨hj.1 i, hj.2 i⟩) ((fibration_iff _).mp (h i))
  constructor
  intro x y sq
  let s (i : I) : CommSq (x.app i) (j.app i) (p.app i) (y.app i) :=
    ⟨NatTrans.congr_app sq.w i⟩
  let a (i : I) : Y.obj i ⟶ A.obj i := (s i).lift
  have left (i : I) : j.app i ≫ a i = x.app i := (s i).fac_left
  have right (i : I) : a i ≫ p.app i = y.app i := (s i).fac_right
  let d : Y ⟶ A := ⟨a, by
    intro i k f
    have := (NatTrans.mono_iff_mono_app _).mp ‹Mono p› k
    apply (cancel_mono (p.app k)).mp
    rw [Category.assoc,right,y.naturality,Category.assoc,p.naturality,← Category.assoc,right]⟩
  exact ⟨⟨⟨d,NatTrans.ext (funext left),NatTrans.ext (funext right)⟩⟩⟩

namespace Filter
variable {U X : Cubes.{u}} (A : Filter U)

theorem reedy : IsReedyFibration (restrict.map A.incl) :=
  (fib_iff _).mp (mono_fibration _ (fun i => Rows.component _ A.fib (Shape.incl.op.obj i)))

abbrev image : Filter (embed.obj (restrict.obj U)) :=
  ⟨_,embed.map (restrict.map A.incl),inferInstance,embed_fibration A.reedy⟩

def simplicial {S : Simplices.{u}} (b : S ⟶ restrict.obj U) :=
  ∃ c : S ⟶ restrict.obj A.obj, c ≫ restrict.map A.incl = b

theorem left (b : X ⟶ U) :
    A.simplicial (restrict.map b) ↔ A.accepts (generated.counit.app X ≫ b) := by
  constructor
  · rintro ⟨c,e⟩
    refine ⟨(generated.homEquiv _ _).symm c,?_⟩
    rw [← generated.homEquiv_naturality_right_symm,e]
    rw [Adjunction.homEquiv_counit]
    exact generated.counit.naturality b
  · rintro ⟨c,e⟩
    refine ⟨generated.homEquiv _ _ c, ?_⟩
    rw [← generated.homEquiv_naturality_right,e,generated.homEquiv_naturality_right]
    rw [Adjunction.homEquiv_unit,generated.right_triangle_components,Category.id_comp]

theorem right (b : X ⟶ embed.obj (restrict.obj U)) :
    A.image.accepts b ↔ A.simplicial ((inclusion.homEquiv _ _).symm b) := by
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨(inclusion.homEquiv _ _).symm c,
      (inclusion.homEquiv_naturality_right_symm c (restrict.map A.incl)).symm⟩
  · rintro ⟨c,e⟩
    refine ⟨inclusion.homEquiv _ _ c, ?_⟩
    change _ ≫ embed.map (restrict.map A.incl) = b
    rw [← inclusion.homEquiv_naturality_right,e,Equiv.apply_symm_apply]

theorem derived (R : Resolution X) (b : X ⟶ U)
    (b' : R.target ⟶ embed.obj (restrict.obj U))
    (h : R.unit ≫ b' = b ≫ inclusion.unit.app U) :
    A.image.accepts b' ↔ A.simplicial (restrict.map b) := by
  rw [A.right]
  have e : restrict.map R.unit ≫ (inclusion.homEquiv _ _).symm b' = restrict.map b := by
    rw [← inclusion.homEquiv_naturality_left_symm,h, inclusion.homEquiv_naturality_left_symm]
    rw [Adjunction.homEquiv_counit,inclusion.left_triangle_components,Category.comp_id]
  constructor
  · rintro ⟨c,k⟩
    exact ⟨restrict.map R.unit ≫ c, by rw [Category.assoc,k,e]⟩
  · rintro ⟨c,k⟩
    have := R.lift A.reedy
    let s : CommSq c (restrict.map R.unit) (restrict.map A.incl)
        ((inclusion.homEquiv _ _).symm b') := ⟨k.trans e.symm⟩
    exact ⟨s.lift,s.fac_right⟩


/-- Every name in the original classifier gives a name after restriction. -/
theorem forward (b : X ⟶ U) : A.accepts b → A.simplicial (restrict.map b) := by
  rintro ⟨c,rfl⟩
  exact ⟨restrict.map c,(restrict.map_comp _ _).symm⟩

theorem unit_square (b : X ⟶ U) :
    A.image.accepts (b ≫ inclusion.unit.app U) ↔ A.simplicial (restrict.map b) := by
  rw [A.right,inclusion.homEquiv_naturality_left_symm,Adjunction.homEquiv_counit,
    inclusion.left_triangle_components,Category.comp_id]

/-- A precise obstruction to descent. If U is local, the subobject A
is local exactly when restriction detects its membership. -/
theorem descent_iff [IsIso (inclusion.unit.app U)] :
    IsIso (inclusion.unit.app A.obj) ↔
      ∀ {X : Cubes.{u}} (b : X ⟶ U), A.simplicial (restrict.map b) → A.accepts b := by
  have nat : inclusion.unit.app A.obj ≫ A.image.incl = A.incl ≫ inclusion.unit.app U :=
    (inclusion.unit.naturality A.incl).symm
  constructor
  · intro h X b t
    obtain ⟨c,hc⟩ := (A.unit_square b).mpr t
    refine ⟨c ≫ inv (inclusion.unit.app A.obj), (cancel_mono (inclusion.unit.app U)).mp ?_⟩
    rw [Category.assoc,Category.assoc,← nat,IsIso.inv_hom_id_assoc,hc]
  · intro h
    let b := A.image.incl ≫ inv (inclusion.unit.app U)
    obtain ⟨c,hc⟩ := h b ((A.unit_square b).mp ⟨𝟙 _, by simp [b]⟩)
    have e : c ≫ inclusion.unit.app A.obj = 𝟙 _ := by
      apply (cancel_mono A.image.incl).mp
      rw [Category.assoc,nat,← Category.assoc,hc]
      simp [b]
    refine ⟨c,?_,e⟩
    apply (cancel_mono A.incl).mp
    rw [Category.assoc,hc,Category.id_comp]
    unfold b
    rw [← Category.assoc,nat,Category.assoc,IsIso.hom_inv_id,Category.comp_id]

theorem reedy_base [IsFibrant (restrict.obj U)] : IsFibrant (restrict.obj A.obj) := by
  have := (fib_iff _).mpr A.reedy
  exact isFibrant_of_fibration (restrict.map A.incl)

theorem embedded_base {Y : Simplices.{u}} [IsFibrant Y] (A : Filter (embed.obj Y)) :
    IsFibrant (restrict.obj A.obj) := by
  have : IsFibrant ((𝟭 Simplices).obj Y) := ‹IsFibrant Y›
  have : IsFibrant (restrict.obj (embed.obj Y)) :=
    isFibrant_of_fibration (inclusion.counit.app Y)
  exact A.reedy_base

theorem reflected_base {Y : Simplices.{u}} [IsFibrant Y] (A : Filter (embed.obj Y)) :
    IsFibrant A.image.obj := by
  have := embedded_base A
  exact preserve_fibrant inclusion_quillen _

/-- With a fibrant simplicial target, the reflected ordinary name always
exists. Any such extension gives the same membership test. -/
theorem extend [IsFibrant (restrict.obj U)] (R : Resolution X) (b : X ⟶ U) :
    ∃ b' : R.target ⟶ embed.obj (restrict.obj U),
      R.unit ≫ b' = b ≫ inclusion.unit.app U := by
  let p := terminal.from (restrict.obj U)
  have := R.lift ((fib_iff p).mp inferInstance)
  let s : CommSq (restrict.map b) (restrict.map R.unit) p (terminal.from _) :=
    ⟨Subsingleton.elim _ _⟩
  refine ⟨inclusion.homEquiv _ _ s.lift,?_⟩
  rw [← inclusion.homEquiv_naturality_left,s.fac_left,Adjunction.homEquiv_unit]
  exact (inclusion.unit.naturality b).symm

end Filter

namespace Tests
variable {U X : Cubes.{u}} (T : Tests U)

theorem restricted (b : X ⟶ U) :
    T.filter.simplicial (restrict.map b) ↔ T.passes (generated.counit.app X ≫ b) :=
  (T.filter.left b).trans (T.classification _)

theorem reflected (R : Resolution X) (b : X ⟶ U)
    (b' : R.target ⟶ embed.obj (restrict.obj U))
    (h : R.unit ≫ b' = b ≫ inclusion.unit.app U) :
    T.filter.image.accepts b' ↔ T.passes (generated.counit.app X ≫ b) :=
  (T.filter.derived R b b' h).trans (T.restricted b)

theorem descent [IsIso (inclusion.unit.app U)] :
    IsIso (inclusion.unit.app T.filter.obj) ↔
      ∀ {X : Cubes.{u}} (b : X ⟶ U), T.passes (generated.counit.app X ≫ b) → T.passes b := by
  rw [T.filter.descent_iff]
  exact ⟨fun h X b t => (T.classification b).mp (h b ((T.restricted b).mpr t)),
    fun h X b t => (T.classification b).mpr (h b ((T.restricted b).mp t))⟩

end Tests
end
end TinyInterval.Derived
