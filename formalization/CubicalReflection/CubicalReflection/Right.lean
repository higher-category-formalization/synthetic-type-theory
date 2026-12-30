import CubicalReflection.Embedded

/-! The interval right adjoint detects relative extensions.
A map is a retract of its interval power via constant lines and the
zero endpoint. Lifting against every mono detects the right adjoint
without assuming fibrancy away from the chosen parameter. -/
open CategoryTheory Limits Opposite HomotopicalAlgebra MorphismProperty
open SSet HigherToposTheory
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace TinyInterval.Derived
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

namespace Tiny

def zero (P : Shape) : P ⟶ P.next :=
  show P.points →o P.points × Fin 2 from ⟨fun x => (x,0), fun _ _ h => ⟨h,le_rfl⟩⟩

def constant (X : Cubes.{u}) : X ⟶ power.obj X where
  app P := X.map (Shape.drop P.unop).op
  naturality P Q i := by
    change X.map i ≫ _ = _ ≫ X.map (Shape.extend.map i.unop).op
    rw [← X.map_comp,← X.map_comp]
    rfl

def endpoint (X : Cubes.{u}) : power.obj X ⟶ X where
  app P := X.map (zero P.unop).op
  naturality P Q i := by
    change X.map (Shape.extend.map i.unop).op ≫ _ = _ ≫ X.map i
    rw [← X.map_comp,← X.map_comp]
    rfl

theorem split (X : Cubes.{u}) : constant X ≫ endpoint X = 𝟙 _ := by
  apply NatTrans.ext
  funext P
  exact (X.map_comp (Shape.drop _).op (zero _).op).symm.trans (X.map_id _)

variable {A D X Y : Cubes.{u}}
theorem constant_natural (i : X ⟶ Y) :
    constant X ≫ power.map i = i ≫ constant Y :=
  NatTrans.ext (funext fun _ => i.naturality (Shape.drop _).op)

theorem endpoint_natural (i : X ⟶ Y) :
    endpoint X ≫ i = power.map i ≫ endpoint Y :=
  NatTrans.ext (funext fun _ => i.naturality (zero _).op)

theorem right_iff (p : A ⟶ D) : trivialFibrations _ (right.map p) ↔ trivialFibrations _ p := by
  rw [← cofibrations_rlp]
  constructor
  · intro h X Y i hi
    have := (tiny.hasLiftingProperty_iff i p).mpr (h _ hi)
    constructor
    intro a b sq
    let s : CommSq (endpoint X ≫ a) (power.map i) p (endpoint Y ≫ b) :=
      ⟨by rw [Category.assoc,sq.w,← Category.assoc,endpoint_natural,Category.assoc]⟩
    refine ⟨⟨⟨constant Y ≫ s.lift, ?_, ?_⟩⟩⟩
    · rw [← Category.assoc, ← constant_natural,Category.assoc,s.fac_left,
        ← Category.assoc,split,Category.id_comp]
    · rw [Category.assoc,s.fac_right,← Category.assoc,split,Category.id_comp]
  · intro h X Y i hi
    exact (tiny.hasLiftingProperty_iff i p).mp (h _ (tiny_quillen.map_cofibration _ hi))

theorem restricted_iff {p : A ⟶ D} {b : Y ⟶ D} {f : X ⟶ A} {q : X ⟶ Y}
    (s : IsPullback f q p b) :
    trivialFibrations _ (pullback.snd (right.map p) (right.map b)) ↔ trivialFibrations _ q := by
  let r := s.map right
  rw [← right_iff q]
  exact ((trivialFibrations _).arrow_mk_iso_iff (CategoryTheory.Arrow.isoMk r.isoPullback
    (Iso.refl _) ((r.isoPullback_hom_snd).trans (Category.comp_id _).symm))).symm

end Tiny

namespace Arrows
variable {E B X : SSet.{u}} (p : E ⟶ B) [InnerFibration p]

abbrev test := right.map (Locus.present.map (display (opFunctor.map p)))
abbrev parameter (f : X ⟶ B) :=
  right.map (Locus.present.map ((ihom Δ[1]).map (opFunctor.map f)))

theorem tiny_iff (f : X ⟶ B) :
    (∃ c : X ⟶ Locus.names p, c ≫ Locus.incl p = f) ↔
      trivialFibrations _ (pullback.snd (test p) (parameter f)) :=
  (cubical_iff p f).trans (Tiny.restricted_iff (square p f)).symm

/-- Arbitrary cubical parameters use the full decoded realization,
including the ordinal groupoid in each vertical degree. -/
theorem tiny_decoded {T : Cubes.{u}} (b : T ⟶ Locus.present.obj B) :
    (∃ c : T ⟶ Locus.present.obj (Locus.names p), c ≫ Locus.display p = b) ↔
      trivialFibrations _ (pullback.snd (test p) (parameter (Locus.decode b))) :=
  (decoded p b).trans (Tiny.restricted_iff (square p _)).symm

end Arrows
end
end TinyInterval.Derived
