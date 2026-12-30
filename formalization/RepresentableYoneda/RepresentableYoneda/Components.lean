import RepresentableYoneda.Compose

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty Opposite
open HigherToposTheory HigherToposTheory.BisimplicialReedy
open LeanFormalizations.CompleteSegalSpaces
open ReedySliceRestriction YonedaArrowComparison
open scoped Simplicial SSet.modelCategoryQuillen

namespace RSTT.Simplicial.Split.Representable
open VerticalSlice
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {A B E X : BisimplicialSet.{u}} {K L : SSet.{u}}
open LeanFormalizations.Quasicategories
variable (a b c : Vertex X)

open SSet
variable {p : A ⟶ X} {q : B ⟶ X} {r : E ⟶ X}

abbrev point {S : SSet.{u}} (f : Δ[0] ⟶ S) := π₀.mk (yonedaEquiv f)

theorem points {S : SSet.{u}} (x : π₀ S) : ∃ f : Δ[0] ⟶ S, point f = x := by
  obtain ⟨x,rfl⟩ := π₀.mk_surjective x
  exact ⟨yonedaEquiv.symm x,by rw [point,Equiv.apply_symm_apply]⟩

theorem push {S T : SSet.{u}} (f : Δ[0] ⟶ S) (g : S ⟶ T) :
    mapπ₀ g (point f) = point (f ≫ g) := by rw [point,point,yonedaEquiv_comp,mapπ₀_mk]

abbrev drop (S : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from S

def onRight (r : E ⟶ X) (f : Δ[0] ⟶ Space p q) : Space q r ⟶ Space p r :=
  seq (drop _ ≫ f) (𝟙 _)

def onLeft (p : A ⟶ X) (g : Δ[0] ⟶ Space q r) : Space p q ⟶ Space p r :=
  seq (𝟙 _) (drop _ ≫ g)

theorem congrSeq {f f' : Δ[0] ⟶ Space p q} {g g' : Δ[0] ⟶ Space q r}
    (h : point f = point f') (k : point g = point g') :
    point (seq f g) = point (seq f' g') := by
  have i := congrArg (mapπ₀ (onLeft p g)) h
  have j := congrArg (mapπ₀ (onRight r f')) k
  have v {S : SSet.{u}} (s : Δ[0] ⟶ S) : s ≫ drop S = 𝟙 _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  simp only [push,onRight,onLeft,baseChange,Category.comp_id,← Category.assoc,v,Category.id_comp] at i j
  exact i.trans j

def mul (x : π₀ (Space p q)) (y : π₀ (Space q r)) : π₀ (Space p r) :=
  point (seq (points x).choose (points y).choose)

theorem mulPoint (f : Δ[0] ⟶ Space p q) (g : Δ[0] ⟶ Space q r) :
    mul (point f) (point g) = point (seq f g) :=
  congrSeq (points _).choose_spec (points _).choose_spec

/-- Objects and maps in the homotopy category of Reedy left fibrations over X. -/
structure Left (X : BisimplicialSet.{u}) where
  total : BisimplicialSet.{u}
  π : total ⟶ X
  left : IsReedyLeftFibration π

instance : Category (Left X) where
  Hom p q := π₀ (Space p.π q.π)
  id p := point (unitMap p.π Δ[0])
  comp f g := mul f g
  id_comp := by
    intro p q f
    obtain ⟨f,rfl⟩ := points f
    rw [mulPoint,unit_seq]
  comp_id := by
    intro p q f
    obtain ⟨f,rfl⟩ := points f
    rw [mulPoint,seq_unit]
  assoc := by
    intro p q r s f g h
    obtain ⟨f,rfl⟩ := points f
    obtain ⟨g,rfl⟩ := points g
    obtain ⟨h,rfl⟩ := points h
    rw [mulPoint,mulPoint,mulPoint,mulPoint,assoc]

variable (hx : IsCompleteSegalSpaceSpec X)

def represented (a : Vertex X) : Left X :=
  ⟨_,rep a,isReedyLeftFibration_covariantRepresentableProjection hx.1 a⟩

def components (a b : Vertex X) : (represented hx a ⟶ represented hx b) ≃ π₀ (edges a b) :=
  Equiv.ofBijective (mapπ₀ (evaluation a b)) (by
    apply (isIso_iff_bijective (π₀Functor.map (evaluation a b))).mp
    unfold evaluation
    rw [CategoryTheory.Functor.map_comp]
    let h := simplicialGeometricWeakEquivalences_invertedBy_components _
      (External.Native.yonedaWeak hx (isReedyLeftFibration_covariantRepresentableProjection hx.1 b) a)
    exact IsIso.comp_isIso)

/-- The Segal homotopy category with ordered mapping spaces. -/
structure Obj {X : BisimplicialSet.{u}} (hx : IsCompleteSegalSpaceSpec X) where
  pt : Vertex X

instance : Category (Obj hx) where
  Hom a b := π₀ (edges b.pt a.pt)
  id a := components hx a.pt a.pt (𝟙 _)
  comp {a b c} f g := components hx c.pt a.pt
    ((components hx c.pt b.pt).symm g ≫ (components hx b.pt a.pt).symm f)
  id_comp := by intros; simp
  comp_id := by intros; simp
  assoc := by intros; simp

def embedding : (Obj hx)ᵒᵖ ⥤ Left X where
  obj a := represented hx a.unop.pt
  map {a b} f := (components hx a.unop.pt b.unop.pt).symm f.unop
  map_id _ := Equiv.symm_apply_apply _ _
  map_comp _ _ := Equiv.symm_apply_apply _ _

def fullyFaithful : (embedding hx).FullyFaithful where
  preimage {a b} f := Quiver.Hom.op (show b.unop ⟶ a.unop from components hx a.unop.pt b.unop.pt f)
  map_preimage _ := Equiv.symm_apply_apply _ _
  preimage_map _ := Quiver.Hom.unop_inj (Equiv.apply_symm_apply _ _)

end
end RSTT.Simplicial.Split.Representable
