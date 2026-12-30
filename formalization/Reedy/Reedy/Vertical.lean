import Reedy.Delta

/-! The vertical boundary test and genuine horizontal weighted limits. -/
open CategoryTheory Opposite
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
open Double
universe u


open Weighted
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K L : Space.{0}} {A B : Space.{u}} {X : Double.{u}}

def vertical (A : Space.{u}) : SSet.{u} where
  obj d := A.level d.unop.len
  map f := TypeCat.ofHom (A.pull (read f.unop))
  map_id _ := by ext z; exact A.id z
  map_comp f g := by ext z; exact (A.comp (read f.unop) (read g.unop) z).symm

def verticalMap (p : Map A B) : vertical A ⟶ vertical B where
  app _ := TypeCat.ofHom p.app
  naturality _ _ f := by ext z; exact p.nat (read f.unop) z

def send (f : Map K A) : space K ⟶ vertical A where
  app _ := TypeCat.ofHom fun x => f.app x.down
  naturality _ _ g := by ext z; exact f.nat (read g.unop) z.down

def receive (f : space K ⟶ vertical A) : Map K A where
  app {n} x := f.app (op ⦋n⦌) ⟨x⟩
  nat a x := ConcreteCategory.congr_hom (f.naturality (write a).op) ⟨x⟩

theorem vertical_lifts (i : Map K L) (p : Map A B) :
    HasLift i p ↔ HasLiftingProperty (weight i) (verticalMap p) := by
  constructor
  · intro h
    refine ⟨fun {f g} sq => ?_⟩
    obtain ⟨l,r,s⟩ := h (receive f) (receive g) (congrArg receive sq.w)
    exact ⟨⟨⟨send l, congrArg send r, congrArg send s⟩⟩⟩
  · intro h f g e
    have t : CommSq (send f) (weight i) (verticalMap p) (send g) := ⟨congrArg send e⟩
    exact ⟨receive t.lift, congrArg receive t.fac_left, congrArg receive t.fac_right⟩

def std (m : ℕ) : space.{u} (standard m) ≅ Δ[m] where
  hom := {
    app _ := TypeCat.ofHom fun x => encode x.down
    naturality _ _ f := by ext; rfl }
  inv := {
    app _ := TypeCat.ofHom fun x => ⟨decode x⟩
    naturality _ _ f := by ext; rfl }
  hom_inv_id := by ext; rfl
  inv_hom_id := by
    apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro x
    exact encode_decode x

def sub {m : ℕ} (D : Part (standard m)) (S : (Δ[m] : SSet.{u}).Subcomplex)
    (test : ∀ {d} (x : (Δ[m] : SSet.{u}) _⦋d⦌), x ∈ S.obj _ ↔ D.test (decode x)) :
    space D.obj ≅ S.toSSet where
  hom := {
    app _ := TypeCat.ofHom fun z => ⟨encode z.down.val, (test _).mpr z.down.property⟩
    naturality _ _ f := by ext; rfl }
  inv := {
    app _ := TypeCat.ofHom fun z => ⟨⟨decode z.val, (test _).mp z.property⟩⟩
    naturality _ _ f := by ext; rfl }
  hom_inv_id := by ext; rfl
  inv_hom_id := by
    apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro x
    exact Subtype.ext (encode_decode x.val)

theorem vertical_test (p : Map A B) :
    BoundaryTest p ↔ SSet.modelCategoryQuillen.I.rlp (verticalMap p) := by
  have t (n : ℕ) : HasLift (rim n).into p ↔
      HasLiftingProperty (SSet.boundary n).ι (verticalMap p) := by
    rw [vertical_lifts]
    exact HasLiftingProperty.iff_of_arrow_iso_left (CategoryTheory.Arrow.isoMk
      (sub (rim n) (SSet.boundary n) boundary) (std n) (by rfl)) _
  constructor
  · rintro h _ _ _ ⟨n⟩
    exact (t n).mp (h n)
  · intro h n
    exact (t n).mpr (h _ (.mk n))

/-- Evaluation at the universal vertical simplex. -/
def atId {n : ℕ} (a : (Weighted.limit K X).level n) :
    space K ⟶ horizontalColumn (obj X) (op ⦋n⦌) where
  app _ := TypeCat.ofHom fun z => a.app (z.down, Transfer.Arrow.id n)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext; intro z
    exact a.nat (read f.unop) (.id _) (z.down, .id _)

/-- Recover the map at all vertical simplices from its universal value. -/
def atAll {n : ℕ} (a : space K ⟶ horizontalColumn (obj X) (op ⦋n⦌)) :
    (Weighted.limit K X).level n where
  app {m l} z := X.pull (.id m) z.2 (a.app (op ⦋m⦌) ⟨z.1⟩)
  nat := by
    intro k l m d b c z
    have e : a.app (op ⦋k⦌) ⟨K.pull b z.1⟩ =
        X.pull b (.id n) (a.app (op ⦋m⦌) ⟨z.1⟩) :=
      ConcreteCategory.congr_hom (a.naturality (write b).op) ⟨z.1⟩
    change X.pull (.id k) (z.2.comp c) (a.app (op ⦋k⦌) ⟨K.pull b z.1⟩) =
      X.pull b c (X.pull (.id m) z.2 _)
    rw [e, X.comp, X.comp]
    rfl

def weightedIso (K : Space.{0}) (X : Double.{u}) :
    vertical (Weighted.limit K X) ≅ horizontalWeightedLimit (obj X) (space K) where
  hom := {
    app d := TypeCat.ofHom (atId (K := K) (X := X) (n := d.unop.len))
    naturality _ _ f := by
      apply ConcreteCategory.hom_ext; intro z; apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro x
      exact (congrArg z.app (Prod.ext (K.id x.down).symm (Eq.refl (read f.unop)))).trans
        (z.nat (.id _) (read f.unop) (x.down, .id _)) }
  inv := {
    app d := TypeCat.ofHom (atAll (K := K) (X := X) (n := d.unop.len))
    naturality _ _ f := by
      apply ConcreteCategory.hom_ext; intro a
      apply Hom.ext; intro m n z
      exact X.comp (.id _) (read f.unop) (.id _) z.2 (a.app (op ⦋m⦌) ⟨z.1⟩) }
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    apply Hom.ext; intro m n z
    exact (a.nat (.id m) z.2 (z.1, .id _)).symm.trans
      (congrArg a.app (Prod.ext (K.id z.1) rfl))
  inv_hom_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro x
    exact X.id (a.app i x)

def weightedArrow (i : Map K L) (X : Double.{u}) :
    CategoryTheory.Arrow.mk (verticalMap (restriction i X)) ≅
    CategoryTheory.Arrow.mk (horizontalRestriction (obj X) (weight i)) :=
  CategoryTheory.Arrow.isoMk (weightedIso L X) (weightedIso K X) (by rfl)

def weightedChange {D F : SSet.{u}} (i : Map K L) (j : D ⟶ F)
    (a : space K ≅ D) (b : space L ≅ F)
    (w : a.hom ≫ j = weight i ≫ b.hom) (X : Double.{u}) :
    CategoryTheory.Arrow.mk (horizontalRestriction (obj X) (weight i)) ≅
    CategoryTheory.Arrow.mk (horizontalRestriction (obj X) j) := by
  let r {U V : SSet.{u}} (c : U ≅ V) :
      horizontalWeightedLimit (obj X) U ≅ horizontalWeightedLimit (obj X) V :=
    { hom := horizontalRestriction (obj X) c.inv
      inv := horizontalRestriction (obj X) c.hom
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
        change c.hom ≫ c.inv ≫ z = z
        rw [CategoryTheory.Iso.hom_inv_id_assoc]
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
        change c.inv ≫ c.hom ≫ z = z
        rw [CategoryTheory.Iso.inv_hom_id_assoc] }
  refine CategoryTheory.Arrow.isoMk (r b) (r a) ?_
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
  change j ≫ b.inv ≫ z = a.inv ≫ weight i ≫ z
  rw [← cancel_epi a.hom, CategoryTheory.Iso.hom_inv_id_assoc, ← Category.assoc, w,
    Category.assoc, CategoryTheory.Iso.hom_inv_id_assoc]

theorem hTest (X : Double.{u}) (n : ℕ) (j : Fin (n+3)) :
    BoundaryTest (restriction (hornPart j).into X) ↔
    SSet.modelCategoryQuillen.I.rlp (horizontalRestriction (obj X) (SSet.horn (n+2) j).ι) := by
  let S := SSet.horn.{u} (n+2) j
  have s {d : ℕ} (x : (Δ[n+2] : SSet.{u}) _⦋d⦌) : x ∈ S.obj _ ↔ (hornPart j).test (decode x) := by
    rw [SSet.mem_horn_iff_notMem_range]
    simp only [Set.mem_range, not_exists, exists_prop]
    rfl
  rw [vertical_test]
  exact MorphismProperty.arrow_mk_iso_iff _ ((weightedArrow _ X) ≪≫
    weightedChange (hornPart j).into S.ι (sub _ _ s) (std _) (by rfl) X)

def HornCondition (X : BisimplicialSet.{u}) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 3)), 0 < i → i < Fin.last (n + 2) →
    SSet.modelCategoryQuillen.I.rlp (horizontalRestriction X (SSet.horn (n+2) i).ι)

theorem condition (X : Double.{u}) : HornCondition (obj X) ↔ Weighted.HornTest X := by
  constructor
  · intro h m j a b
    match m with
    | 0 | 1 => omega
    | n+2 => exact (hTest X n j).mpr (h n j a b)
  · exact fun h n j a b => (hTest X n j).mp (h _ j a b)

theorem segal (X : Double.{u}) :
    IsSegalSpace (obj X) ↔ IsReedyFibrant (obj X) ∧ Weighted.HornTest X := by
  exact and_congr_right fun _ => condition X

end
end RSTT.Simplicial.Transfer.Reedy
