import GrothAction

/-! Transport along parameterized triangles. These are laws for the actual
map into sections, invariant under the choice of prism lifts. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.TwistedTransfer
open YonedaBridge
open Simplicial.SpaceBridge Simplicial.Split
open MonoidalClosed
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500

namespace Laws
open SSet CartesianMonoidalCategory Simplicial.DiagramTransport

variable {B E C T Z D : SSet.{u}} {p : E ⟶ C}

/-- A transport with specified endpoints over a family of lines. -/
def Motion (p : E ⟶ C) (b : Z ⊗ Δ[1] ⟶ C) (x y : Z ⟶ E) : Prop :=
  ∃ l : Z ⊗ Δ[1] ⟶ E, l ≫ p = b ∧ SSet.ι₀ ≫ l = x ∧ SSet.ι₁ ≫ l = y

theorem change {Z' : SSet.{u}} (k : Z' ⟶ Z) {b : Z ⊗ Δ[1] ⟶ C} {x y : Z ⟶ E}
    (h : Motion p b x y) : Motion p ((k ▷ _) ≫ b) (k ≫ x) (k ≫ y) := by
  obtain ⟨l,rfl,rfl,rfl⟩ := h
  exact ⟨(k ▷ _) ≫ l, Category.assoc _ _ _, SSet.ι₀_comp_assoc _ _, SSet.ι₁_comp_assoc _ _⟩

theorem stationary (x : Z ⟶ E) :
    Motion p (fst _ _ ≫ x ≫ p) x x :=
  ⟨fst _ _ ≫ x, Category.assoc _ _ _, by simp, by simp⟩

private theorem initial (Z : SSet.{u}) :
    CartesianMonoidalCategory.lift (𝟙 Z) (stdSimplex.isTerminalObj₀.from Z) ≫ Z ◁ stdSimplex.δ (1 : Fin 2) = SSet.ι₀ := by rfl

private theorem finalPt (Z : SSet.{u}) :
    CartesianMonoidalCategory.lift (𝟙 Z) (stdSimplex.isTerminalObj₀.from Z) ≫ Z ◁ stdSimplex.δ (0 : Fin 2) = SSet.ι₁ := by rfl

/-- A coherent triangle downstairs determines composition, including
arbitrary parameters. We need only the inner horn here. -/
theorem triangle (hp : leftFibrations p) (u : Z ⊗ Δ[2] ⟶ C) {x y z : Z ⟶ E}
    (h : Motion p (Z ◁ stdSimplex.δ (2 : Fin 3) ≫ u) x y)
    (k : Motion p (Z ◁ stdSimplex.δ (0 : Fin 3) ≫ u) y z) :
    Motion p (Z ◁ stdSimplex.δ (1 : Fin 3) ≫ u) x z := by
  obtain ⟨f,hf,rfl,rfl⟩ := h
  obtain ⟨g,hg,e,rfl⟩ := k
  have c : stdSimplex.δ (0 : Fin 2) ≫ curry f = stdSimplex.δ (1 : Fin 2) ≫ curry g := by
    apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,uncurry_natural_left,uncurry_curry]
    let a := CartesianMonoidalCategory.lift (𝟙 Z) (stdSimplex.isTerminalObj₀.from Z)
    have ha : fst Z Δ[0] ≫ a = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [a]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← initial,← finalPt,Category.assoc,Category.assoc] at e
    have w := congrArg (fst Z Δ[0] ≫ ·) e.symm
    rw [← Category.assoc,← Category.assoc (fst _ _) a,ha,Category.id_comp] at w
    exact w
  obtain ⟨a,af,ag⟩ := horn₂₁.isPushout.exists_desc _ _ c
  have sq : CommSq a (horn 2 1).ι ((ihom Z).map p) (curry u) := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc,af,← Category.assoc,horn.ι_ι,
        ← curry_natural_right,hf,curry_natural_left]
    · rw [← Category.assoc,ag,← Category.assoc,horn.ι_ι,
        ← curry_natural_right,hg,curry_natural_left]⟩
  have hl : HasLiftingProperty (horn 2 1).ι ((ihom Z).map p) :=
    leftFibrations_le_innerFibrations _ (leftFibrations_ihom_map Z hp) _ (.intro 1 (by decide) (by decide))
  let t := uncurry sq.lift
  have tf : Z ◁ stdSimplex.δ (2 : Fin 3) ≫ t = f := by
    unfold t
    rw [← uncurry_natural_left,
      ← horn.ι_ι_assoc (1 : Fin 3) 2 (by decide), sq.fac_left,af,uncurry_curry]
  have tg : Z ◁ stdSimplex.δ (0 : Fin 3) ≫ t = g := by
    unfold t
    rw [← uncurry_natural_left,
      ← horn.ι_ι_assoc (1 : Fin 3) 0 (by decide), sq.fac_left,ag,uncurry_curry]
  refine ⟨Z ◁ stdSimplex.δ (1 : Fin 3) ≫ t, ?_, ?_, ?_⟩
  · rw [Category.assoc]
    unfold t
    rw [← uncurry_natural_right, sq.fac_right, uncurry_curry]
  · rw [← tf,← initial,Category.assoc,Category.assoc,← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) by
          simp only [CosimplicialObject.δ, ← Functor.map_comp]
          exact congrArg SSet.stdSimplex.map (by decide)]
  · rw [← tg,← finalPt,Category.assoc,Category.assoc,← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from rfl]

/-- The two lifts agree after taking homotopy, in the section space
with its base fixed. -/
theorem unique (hp : leftFibrations p) {r : D ⟶ C}
    {b : (D ⊗ T) ⊗ Δ[1] ⟶ C} {x : D ⊗ T ⟶ E} {f g : T ⟶ sectionSpace p r}
    (a : Motion p b x (sectionSpaceHomEquiv p r T f).val)
    (d : Motion p b x (sectionSpaceHomEquiv p r T g).val) :
    Nonempty (SSet.Homotopy f g) := by
  obtain ⟨l,hl,sl,el⟩ := a
  obtain ⟨m,hm,sm,em⟩ := d
  exact same_action hp (hl.trans hm.symm) (sl.trans sm.symm) el.symm em.symm

theorem compose (hp : leftFibrations p) {r : D ⟶ C}
    (u : (D ⊗ T) ⊗ Δ[2] ⟶ C) {x y : D ⊗ T ⟶ E} {f g : T ⟶ sectionSpace p r}
    (a : Motion p (_ ◁ stdSimplex.δ (2 : Fin 3) ≫ u) x y)
    (b : Motion p (_ ◁ stdSimplex.δ (0 : Fin 3) ≫ u) y (sectionSpaceHomEquiv p r T f).val)
    (c : Motion p (_ ◁ stdSimplex.δ (1 : Fin 3) ≫ u) x (sectionSpaceHomEquiv p r T g).val) :
    Nonempty (SSet.Homotopy f g) := unique hp (triangle hp u a b) c

variable (p : E ⟶ C) (F G : B ⟶ C) (hp : leftFibrations p)
open CartesianMonoidalCategory

abbrev line :=
  (α_ (pullback p F) (diagramRightMappingSpace F G) Δ[1]).hom ≫
    uncurry (cylinderFamilyPrism (rightMappingSpaceCylinderInclusion
      (B.functionSpaceVertexEquiv C F) (B.functionSpaceVertexEquiv C G)) ≫
        (MonoidalClosed.pre (pullback.snd p F)).app C)

theorem diagram :
    Motion p (line p F G) (fst _ _ ≫ pullback.fst p F)
      (sectionSpaceHomEquiv p (diagramSourceProjection p F ≫ G) _
        (diagramRightMappingToSections p F G hp)).val := by
  refine ⟨(α_ _ _ Δ[1]).hom ≫ uncurry (diagramRightMappingPrismLift p F G hp), ?_, ?_, ?_⟩
  · rw [Category.assoc,← uncurry_natural_right,prism_over]
  · change _ ◁ SSet.ι₀ ≫ uncurry _ = _
    rw [← uncurry_natural_left,diagramRightMappingPrismLift_initial]
    have e := uncurry_functionSpaceDiagramPoint (pullback.fst p F)
      (diagramRightMappingSpace F G)
    simp only [functionSpaceDiagramPoint,SSet.yonedaEquiv_symm_zero,SSet.comp_const] at e
    exact e
  · have e := diagramRightMappingToSections_family p F G hp (𝟙 _)
    simp only [Category.id_comp,whiskerLeft_id] at e
    rw [e,uncurry_natural_left]
    rfl

abbrev tested (q : T ⟶ diagramRightMappingSpace F G) :=
  ((B ◁ q) ▷ Δ[1]) ≫ (α_ _ _ _).hom ≫ uncurry
    (cylinderFamilyPrism (rightMappingSpaceCylinderInclusion
      (B.functionSpaceVertexEquiv C F) (B.functionSpaceVertexEquiv C G)))

abbrev sectionMap (q : T ⟶ diagramRightMappingSpace F G) :=
  q ≫ diagramRightMappingToSections p F G hp

abbrev endpoint (q : T ⟶ diagramRightMappingSpace F G) :=
  (sectionSpaceHomEquiv p (diagramSourceProjection p F ≫ G) T (sectionMap p F G hp q)).val

abbrev drop := pullback.snd p F

theorem motion (q : T ⟶ diagramRightMappingSpace F G) :
    Motion p (((drop p F ▷ T) ▷ _) ≫ tested F G q) (fst _ _ ≫ pullback.fst p F)
      (endpoint p F G hp q) := by
  have h := change (pullback p F ◁ q) (diagram p F G hp)
  unfold endpoint sectionMap
  rw [sectionSpaceHomEquiv_comp_parameter]
  rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc] at h
  suffices a : (pullback p F ◁ q) ▷ Δ[1] ≫ line p F G =
      ((drop p F ▷ T) ▷ _) ≫ tested F G q by rwa [a] at h
  rw [line,tested,uncurry_pre_app]
  rfl

/-- Restrict both the base and the transformation parameter. A generalized
input x may itself depend on both. -/
theorem input (q : T ⟶ diagramRightMappingSpace F G) (s : Z ⟶ B) (t : Z ⟶ T)
    (x : Z ⟶ E) (hx : x ≫ p = s ≫ F) :
    Motion p ((CartesianMonoidalCategory.lift s t ▷ _) ≫ tested F G q) x
      (CartesianMonoidalCategory.lift (pullback.lift x s hx) t ≫ endpoint p F G hp q) := by
  have h := change (CartesianMonoidalCategory.lift (pullback.lift x s hx) t) (motion p F G hp q)
  rw [CartesianMonoidalCategory.lift_fst_assoc,pullback.lift_fst,
    ← Category.assoc,← MonoidalCategory.comp_whiskerRight,drop] at h
  simpa using h

/-- Apply the actual HCFP transport to a family of inputs over d.
Parameters occur in the inputs and in the transformation. -/
def applyTo (q : T ⟶ diagramRightMappingSpace F G) (d : D ⟶ B)
    (x : T ⟶ sectionSpace p (d ≫ F)) : T ⟶ sectionSpace p (d ≫ G) :=
  (sectionSpaceHomEquiv p (d ≫ G) T).symm
    ⟨CartesianMonoidalCategory.lift
        (pullback.lift (sectionSpaceHomEquiv p (d ≫ F) T x).val (fst D T ≫ d)
          ((sectionSpaceHomEquiv p (d ≫ F) T x).property.trans (Category.assoc _ _ _).symm))
        (snd D T) ≫ endpoint p F G hp q, by
      rw [Category.assoc, endpoint,
        (sectionSpaceHomEquiv p _ T (sectionMap p F G hp q)).property]
      simp [diagramSourceProjection]⟩

abbrev along (q : T ⟶ diagramRightMappingSpace F G) (d : D ⟶ B) :=
  ((d ▷ T) ▷ Δ[1]) ≫ tested F G q

theorem computes (q : T ⟶ diagramRightMappingSpace F G) (d : D ⟶ B)
    (x : T ⟶ sectionSpace p (d ≫ F)) :
    Motion p (along F G q d) (sectionSpaceHomEquiv p (d ≫ F) T x).val
      (sectionSpaceHomEquiv p (d ≫ G) T (applyTo p F G hp q d x)).val := by
  rw [applyTo,Equiv.apply_symm_apply]
  have h := input p F G hp q (fst D T ≫ d) (snd D T) _
    ((sectionSpaceHomEquiv p (d ≫ F) T x).property.trans (Category.assoc _ _ _).symm)
  have e : CartesianMonoidalCategory.lift (fst D T ≫ d) (snd D T) = d ▷ T := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rwa [e] at h

/-- Degenerate lines act by the identity up to homotopy in sections. -/
theorem identity (q : T ⟶ diagramRightMappingSpace F F) (d : D ⟶ B)
    (e : along F F q d = fst _ _ ≫ fst _ _ ≫ d ≫ F)
    (x : T ⟶ sectionSpace p (d ≫ F)) :
    Nonempty (SSet.Homotopy (applyTo p F F hp q d x) x) := by
  apply unique hp (computes p F F hp q d x)
  have h := stationary (p := p) (sectionSpaceHomEquiv p (d ≫ F) T x).val
  rw [(sectionSpaceHomEquiv p (d ≫ F) T x).property,← e] at h
  exact h

/-- The two presentations of a restricted prism may have different
chosen lifts. Only their base maps have to agree. -/
theorem baseChange {B' : SSet.{u}} (j : B' ⟶ B)
    (d : D ⟶ B') (q : T ⟶ diagramRightMappingSpace F G)
    (q' : T ⟶ diagramRightMappingSpace (j ≫ F) (j ≫ G))
    (e : along (j ≫ F) (j ≫ G) q' d = along F G q (d ≫ j))
    (x : T ⟶ sectionSpace p ((d ≫ j) ≫ F)) :
    Nonempty (SSet.Homotopy (applyTo p (j ≫ F) (j ≫ G) hp q' d x)
      (applyTo p F G hp q (d ≫ j) x)) := by
  apply unique hp (computes p (j ≫ F) (j ≫ G) hp q' d x)
  rw [e]
  exact computes p F G hp q (d ≫ j) x

/-- A two-simplex over the same parameter supplies the comparison
between successive transports and transport along its long edge. -/
theorem composition (H : B ⟶ C) (d : D ⟶ B)
    (q : T ⟶ diagramRightMappingSpace F G)
    (r : T ⟶ diagramRightMappingSpace G H)
    (s : T ⟶ diagramRightMappingSpace F H)
    (u : (D ⊗ T) ⊗ Δ[2] ⟶ C)
    (a : (D ⊗ T) ◁ stdSimplex.δ (2 : Fin 3) ≫ u = along F G q d)
    (b : (D ⊗ T) ◁ stdSimplex.δ (0 : Fin 3) ≫ u = along G H r d)
    (c : (D ⊗ T) ◁ stdSimplex.δ (1 : Fin 3) ≫ u = along F H s d)
    (x : T ⟶ sectionSpace p (d ≫ F)) :
    Nonempty (SSet.Homotopy
      (applyTo p G H hp r d (applyTo p F G hp q d x)) (applyTo p F H hp s d x)) :=
  compose hp u (a.symm ▸ computes p F G hp q d x)
    (b.symm ▸ computes p G H hp r d (applyTo p F G hp q d x))
    (c.symm ▸ computes p F H hp s d x)

private theorem tested_eq (q : T ⟶ diagramRightMappingSpace F G) :
    tested F G q = (α_ _ _ _).hom ≫ uncurry
      (cylinderFamilyPrism (q ≫ rightMappingSpaceCylinderInclusion
        (B.functionSpaceVertexEquiv C F) (B.functionSpaceVertexEquiv C G))) := by
  rw [cylinderFamilyPrism_precomp, uncurry_natural_left]
  rfl

variable {B' : SSet.{u}} (j : B' ⟶ B)

/-- Precomposition acts on the actual right mapping object. -/
def restrict : diagramRightMappingSpace F G ⟶ diagramRightMappingSpace (j ≫ F) (j ≫ G) :=
  HigherToposTheory.rightMappingSpaceMap ((MonoidalClosed.pre j).app C)
    (B.functionSpaceVertexEquiv C F) (B.functionSpaceVertexEquiv C G) ≫
  eqToHom (by rw [functionSpaceVertexEquiv_pre,functionSpaceVertexEquiv_pre])

theorem restrict_along (d : D ⟶ B') (q : T ⟶ diagramRightMappingSpace F G) :
    along (j ≫ F) (j ≫ G) (q ≫ restrict F G j) d = along F G q (d ≫ j) := by
  rw [along,along,tested_eq,tested_eq,restrict,Category.assoc q,Category.assoc,
    cylinderFamilyPrism_rightMappingMapTo q ((MonoidalClosed.pre j).app C)
      (functionSpaceVertexEquiv_pre j F) (functionSpaceVertexEquiv_pre j G),
    uncurry_pre_app]
  rfl

theorem restrict_action (d : D ⟶ B') (q : T ⟶ diagramRightMappingSpace F G)
    (x : T ⟶ sectionSpace p ((d ≫ j) ≫ F)) :
    Nonempty (SSet.Homotopy (applyTo p (j ≫ F) (j ≫ G) hp (q ≫ restrict F G j) d x)
      (applyTo p F G hp q (d ≫ j) x)) :=
  baseChange p F G hp j d q _ (restrict_along F G j d q) x

private abbrev star : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private def atPoint (T : SSet.{u}) : T ⟶ HigherToposTheory.rightMappingSpace star.{u} star :=
  SSet.const ((rightMappingSpaceVertexEquiv star star).symm (Edge.id _)) ≫
    (HigherToposTheory.rightMappingSpaceIso star star).inv

private theorem fixed {A : SSet.{u}} (x : A _⦋0⦌) :
    (SSet.const (X := Δ[0]) x).app _ star = x := by
  simp

/-- The constant family at an identity, obtained by mapping the
identity of the point along the vertex F. -/
def units (T : SSet.{u}) : T ⟶ diagramRightMappingSpace F F :=
  let x := B.functionSpaceVertexEquiv C F
  atPoint T ≫ HigherToposTheory.rightMappingSpaceMap (SSet.const x) star star ≫
    eqToHom (by rw [fixed])

theorem unit_line (d : D ⟶ B) :
    along F F (units F T) d = fst _ _ ≫ fst _ _ ≫ d ≫ F := by
  let x := B.functionSpaceVertexEquiv C F
  rw [along,tested_eq,units,Category.assoc,Category.assoc,
    cylinderFamilyPrism_rightMappingMapTo (atPoint T) (SSet.const x)
      (fixed x) (fixed x),SSet.comp_const]
  have e := uncurry_functionSpaceDiagramPoint F (T ⊗ Δ[1])
  simp only [functionSpaceDiagramPoint,SSet.yonedaEquiv_symm_zero,SSet.comp_const] at e
  rw [e]
  rfl

theorem unit_action (d : D ⟶ B) (x : T ⟶ sectionSpace p (d ≫ F)) :
    Nonempty (SSet.Homotopy (applyTo p F F hp (units F T) d x) x) :=
  identity p F hp _ d (unit_line F d) x

/-- Simultaneous substitution of a parameter in the transformation and
the input commutes strictly with the chosen action. -/
theorem parameter {T' : SSet.{u}} (t : T' ⟶ T)
    (q : T ⟶ diagramRightMappingSpace F G) (d : D ⟶ B) (x : T ⟶ sectionSpace p (d ≫ F)) :
    t ≫ applyTo p F G hp q d x = applyTo p F G hp (t ≫ q) d (t ≫ x) := by
  apply (sectionSpaceHomEquiv p _ _).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_parameter, applyTo,applyTo, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  simp only [endpoint,sectionMap,Category.assoc,sectionSpaceHomEquiv_comp_parameter]
  rw [← Category.assoc,← Category.assoc _ (pullback p F ◁ t)]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · apply pullback.hom_ext <;> simp
  · simp

/-- Composition supplied directly as a parameterized triangle of diagrams.
Its three faces are the cylinders associated to q, r and s. -/
abbrev cylinder {M N : B ⟶ C} (q : T ⟶ diagramRightMappingSpace M N) :=
  cylinderFamilyPrism (q ≫ rightMappingSpaceCylinderInclusion
    (B.functionSpaceVertexEquiv C M) (B.functionSpaceVertexEquiv C N))

private theorem face (q : T ⟶ diagramRightMappingSpace F G)
    (w : T ⊗ Δ[2] ⟶ (ihom B).obj C) (i : Fin 3)
    (e : T ◁ stdSimplex.δ i ≫ w = cylinder q) (d : D ⟶ B) :
    (D ⊗ T) ◁ stdSimplex.δ i ≫ ((d ▷ T) ▷ _) ≫
      (α_ B T Δ[2]).hom ≫ uncurry w = along F G q d := by
  unfold cylinder at e
  rw [along,tested_eq,← e,uncurry_natural_left]
  rfl

theorem diagram_triangle (H : B ⟶ C) (d : D ⟶ B)
    (q : T ⟶ diagramRightMappingSpace F G)
    (r : T ⟶ diagramRightMappingSpace G H)
    (s : T ⟶ diagramRightMappingSpace F H)
    (w : T ⊗ Δ[2] ⟶ (ihom B).obj C)
    (a : T ◁ stdSimplex.δ (2 : Fin 3) ≫ w = cylinder q)
    (b : T ◁ stdSimplex.δ (0 : Fin 3) ≫ w = cylinder r)
    (c : T ◁ stdSimplex.δ (1 : Fin 3) ≫ w = cylinder s)
    (x : T ⟶ sectionSpace p (d ≫ F)) :
    Nonempty (SSet.Homotopy
      (applyTo p G H hp r d (applyTo p F G hp q d x)) (applyTo p F H hp s d x)) :=
  composition p F G hp H d q r s _ (face F G q w _ a d) (face G H r w _ b d)
    (face F H s w _ c d) x

end Laws
end
end RSTT.TwistedTransfer
