import HigherFin.Coefficients
import LeanFormalizations.CompleteSegalSpaces.Finality

/-! Strict groupoid coefficients and nonidentity loops in Yoneda mapping spaces. -/

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.CompleteSegalSpaces
open RSTT.Simplicial.Transfer.Reedy RSTT.RezkComparison RSTT.Simplicial.Split
open scoped Simplicial SSet.modelCategoryQuillen
namespace RSTT.ClassifyingDiagram.Higher
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
variable (G : Type u) [Groupoid.{u} G] (n : ℕ)

def idx : Fin (n+1) ⥤ Box.{u} 0 n where
  obj i := (⟨0⟩,⟨⟨i⟩⟩)
  map _ := (𝟙 _,())

def val (x : Box.{u} 0 n) := x.2.as.down
abbrev ray (i : Fin (n+1)) : (0 : Fin (n+1)) ⟶ i := homOfLE (Fin.zero_le i)

/-- Extend a chain in a groupoid to the full vertical grid by inverses. -/
def freely (v : Fin (n+1) ⥤ G) : Grid G 0 n where
  obj p := v.obj (val n p)
  map {p q} _ := inv (v.map (ray n (val n p))) ≫ v.map (ray n (val n q))
  map_id _ := IsIso.inv_hom_id _
  map_comp _ _ := by simp

def chains : Grid G 0 n ≃ (Fin (n+1) ⥤ G) where
  toFun v := idx.{u} n ⋙ v
  invFun := freely G n
  left_inv v := by
    refine CategoryTheory.Functor.ext ?_ ?_
    · rintro ⟨⟨x⟩,p⟩
      fin_cases x
      rfl
    · rintro ⟨⟨x⟩,p⟩ ⟨⟨y⟩,q⟩ f
      fin_cases x; fin_cases y
      change inv (v.map ((idx.{u} n).map (ray n p.as.down))) ≫
        v.map ((idx.{u} n).map (ray n q.as.down)) = 𝟙 _ ≫ v.map f ≫ 𝟙 _
      have h : (idx.{u} n).map (ray n q.as.down) = (idx.{u} n).map (ray n p.as.down) ≫ f :=
        Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      rw [h,CategoryTheory.Functor.map_comp,IsIso.inv_hom_id_assoc,Category.id_comp,Category.comp_id]
  right_inv v := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro p q f
    change inv (v.map (ray n p)) ≫ v.map (ray n q) = 𝟙 _ ≫ v.map f ≫ 𝟙 _
    rw [Category.id_comp,Category.comp_id]
    have h : ray n q = ray n p ≫ f := Subsingleton.elim _ _
    rw [h,CategoryTheory.Functor.map_comp,IsIso.inv_hom_id_assoc]

def zeroIso : objects (nerve G) ≅ nerve G :=
  NatIso.ofComponents (fun d => ((cells G 0 d.unop.len).trans (chains G d.unop.len)).toIso)
    (by
      intro d d' θ
      apply ConcreteCategory.hom_ext
      intro z
      change (idx.{u} d'.unop.len ⋙ cells G 0 d'.unop.len
        (((diagram G).obj (op ⦋0⦌)).map θ z)) = _
      exact congrArg (fun D => idx.{u} d'.unop.len ⋙ D) (cells_v z θ.unop))

theorem kan : (nerve G).KanComplex := by
  let : (objects (nerve G)).KanComplex := coherentNerve_level_kanComplex (nerve G) 0
  exact HomotopicalAlgebra.isFibrant_of_fibration (zeroIso G).inv

attribute [local instance] kan
variable {C : Type u} [SmallCategory C] {F : SetFamily C} {b : C} (ρ : Names b F) (c : C)

def concrete : fiber (coefficient (nerve G) F) (vertex C c) ≅
    (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj (F.el c) ⊗ nerve G :=
  identify (nerve G) ρ c ≪≫ whiskerLeftIso _ (zeroIso G)

theorem groups : (MorphismProperty.monomorphisms SSet).rlp
    (read (nerve G) ρ c ≫ (_ ◁ (zeroIso G).hom)) :=
  (MorphismProperty.monomorphisms SSet).rlp.comp_mem _ _ (transfer _ ρ c)
    (MorphismProperty.rlp_of_isIso _ _)

include ρ in
theorem retract (x : F.el c) :
    ∃ (i : nerve G ⟶ fiber (coefficient (nerve G) F) (vertex C c))
      (p : fiber (coefficient (nerve G) F) (vertex C c) ⟶ nerve G), i ≫ p = 𝟙 _ := by
  let k : nerve G ⟶ (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj (F.el c) :=
    { app := fun _ => ↾fun _ => x
      naturality := by intros; rfl }
  refine ⟨CartesianMonoidalCategory.lift k (𝟙 _) ≫ (concrete G ρ c).inv,
    (concrete G ρ c).hom ≫ snd _ _,?_⟩
  rw [Category.assoc,Iso.inv_hom_id_assoc,lift_snd]

theorem detects {S : SSet.{u}} (i : nerve G ⟶ S) (p : S ⟶ nerve G)
    (w : i ≫ p = 𝟙 _) {x : G} {g h : x ⟶ x} (e : g ≠ h) :
    ∃ y : S.HomotopyCategory, ∃ f : y ⟶ y, f ≠ 𝟙 y := by
  let a := nerveFunctorCompHoFunctorIso.app (Cat.of G)
  let j := a.inv ≫ SSet.hoFunctor.map i
  let k := SSet.hoFunctor.map p ≫ a.hom
  have u : j ≫ k = 𝟙 (Cat.of G) := by
    dsimp only [j,k]
    rw [Category.assoc, ← Category.assoc (SSet.hoFunctor.map i),← CategoryTheory.Functor.map_comp,
      w,CategoryTheory.Functor.map_id,Category.id_comp,Iso.inv_hom_id]
    rfl
  have v : j.toFunctor ⋙ k.toFunctor = 𝟭 G := congrArg Cat.Hom.toFunctor u
  have : (j.toFunctor ⋙ k.toFunctor).Faithful := by rw [v]; exact ⟨fun h => h⟩
  have := CategoryTheory.Functor.Faithful.of_comp j.toFunctor k.toFunctor
  refine ⟨j.toFunctor.obj x,?_⟩
  by_contra! a'
  exact e (j.toFunctor.map_injective ((a' (j.toFunctor.map g)).trans (a' (j.toFunctor.map h)).symm))

theorem skeleton (K : SSet.{0}) [K.KanComplex] (s : Pointed.Size) :
    (MorphismProperty.monomorphisms SSet).rlp (read K Pointed.names s) :=
  transfer K Pointed.names s

theorem allPointed (K : SSet.{1}) [K.KanComplex] (s : Pointed.All) :
    (MorphismProperty.monomorphisms SSet).rlp (read K Pointed.allNames s) :=
  transfer K Pointed.allNames s

abbrev Perm := Equiv.Perm (Fin 2)
abbrev BG := SingleObj Perm

def hasLoop (S : SSet.{u}) : Prop :=
  ∃ y : S.HomotopyCategory, ∃ f : y ⟶ y, f ≠ 𝟙 y

theorem permutation {S : SSet.{0}} (i : nerve BG ⟶ S) (p : S ⟶ nerve BG)
    (w : i ≫ p = 𝟙 _) : hasLoop S := by
  have e : Equiv.swap (0 : Fin 2) 1 ≠ (1 : Perm) := by
    intro j
    have h := congrArg (fun t : Perm => t 0) j
    simp at h
  exact detects BG i p w (x := SingleObj.star Perm)
    (g := Equiv.swap (0 : Fin 2) 1) (h := (1 : Perm)) e

theorem loop (s : Pointed.Size) :
    hasLoop (fiber (coefficient (nerve BG) Pointed.underlying) (vertex Pointed.Size s)) := by
  obtain ⟨i,p,w⟩ := retract BG Pointed.names s (show Pointed.Elem s from 0)
  exact permutation i p w

theorem mappingLoop (s : Pointed.Size) :
    hasLoop (verticalSliceMappingSpace (coefficient (nerve BG) Pointed.underlying)
      (covariantRepresentableProjection (diagram Pointed.Size) (vertex Pointed.Size s))) := by
  obtain ⟨i,p,w⟩ := retract BG Pointed.names s (show Pointed.Elem s from 0)
  obtain ⟨l,r⟩ := RelativeYoneda.sectionOf (RelativeYoneda.join (vertex Pointed.Size s)
    (complete Pointed.Size) (leftCoefficient (nerve BG) Pointed.names))
  exact permutation (i ≫ l) (covariantYonedaEvaluation _ (vertex Pointed.Size s) ≫ p)
    (by rw [Category.assoc,← Category.assoc l,r,Category.id_comp,w])

end
end RSTT.ClassifyingDiagram.Higher
