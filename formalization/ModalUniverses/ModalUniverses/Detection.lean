import ModalUniverses.Vertical

/-!
The two internal equivalence tests. Compute vertical lines at the
display, then pull them to any context by its name.
-/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty HigherToposTheory
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4800

namespace World.Detection
open Lock Rules OpenCodes.Geometry AtPoint
open RSTT.Simplicial.Transfer.Geometric RSTT.Simplicial.Families.Covariant
open RSTT.Simplicial.Split.Parameter
open World.LineTest

variable {V W X : Double.{u}} (A : TypeOver W)

/-- Display of lines over a constant base with its initial vertex. -/
def lines : TypeOver W :=
  ⟨⟨_,_,A.d.p.comp (LineTest.ev A.d.p),isReedyFibration_comp
      (vertical_fib _ A.d.ok) A.d.ok⟩,A.name⟩

abbrev point := (Sec.var A.d.p A.name).map
abbrev line := (Sec.var (lines A).d.p A.name).map

def insert : Parameter.Field A (lines A) :=
  ⟨(LineTest.constant A.d.p).comp (point A),(Sec.var _ _).lies⟩

/-- The internal isEquiv predicate for the constant line in the slice. -/
def iNull := equivalent A (lines A) (insert A)

theorem reindex (q : Hom V W) : iNull (A.pull q) = (iNull A).pull q :=
  Pasting.equivalent_pull A (lines A) (insert A) q

private theorem base (z : Hom V (vertical A.projection)) :
    A.d.p.comp ((point A).comp (toLine A.projection z)) =
      (A.name.comp (A.projection.comp ((LineTest.ev A.projection).comp z))).comp
        (fst V intervalObject) :=
  (congrArg (fun w => Hom.comp w (toLine A.projection z)) (Sec.var A.d.p A.name).lies).trans
    (congrArg A.name.comp (represents A.projection z))

def down (z : Hom V (vertical A.projection)) : Hom V (lines A).total :=
  Sec.extend (A.projection.comp ((LineTest.ev A.projection).comp z))
    ⟨ofLine A.d.p _ _ (base A z), congrArg (fun w => Hom.comp w (pinAt V 0)) (base A z)⟩

def assemble (z : Hom V (lines A).total) : Hom (prod V intervalObject) A.total :=
  Sec.extend ((lines A).projection.comp (z.comp (fst V intervalObject)))
    ⟨toLine A.d.p ((line A).comp z), (represents A.d.p ((line A).comp z)).trans
      (congrArg (fun m => Hom.comp m (z.comp (fst V intervalObject)))
        (Sec.var (lines A).d.p A.name).lies)⟩

def up (z : Hom V (lines A).total) : Hom V (vertical A.projection) :=
  ofLine A.projection ((lines A).projection.comp z) (assemble A z) rfl

theorem line_ext {p : Hom V W} {s t : Hom X (vertical p)}
    (e : toLine p s = toLine p t) : s = t := by
  have k := congrArg (fun v => Hom.comp v (pinAt X 0)) e
  have hx (y : Hom X (vertical p)) : (toLine p y).comp (pinAt X 0) = (LineTest.ev p).comp y :=
    LineTest.initial p y
  have d := ((hx s).symm.trans k).trans (hx t)
  have c : (Sec.var (a29 p) (input p)).map.comp s =
      (Sec.var (a29 p) (input p)).map.comp t := uncurry_inj e
  exact Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at d z) (Hom.at c z))

theorem lower (z : Hom V (vertical A.projection)) :
    toLine A.d.p ((line A).comp ((down A (.id _)).comp z)) =
      (point A).comp (toLine A.projection z) := by
  have h : toLine A.d.p ((line A).comp (down A (.id _))) =
      (point A).comp (toLine A.projection (.id _)) :=
    to_of A.d.p _ _ (base A (.id _))
  exact congrArg (fun k => Hom.comp k (over z intervalObject)) h

theorem upper (z : Hom V (lines A).total) :
    toLine A.projection ((up A (.id _)).comp z) = assemble A z := by
  have h : toLine A.projection (up A (.id _)) = assemble A (.id _) :=
    to_of A.projection _ (assemble A (.id _)) rfl
  exact congrArg (fun k => Hom.comp k (over z intervalObject)) h

theorem inverse_left : (up A (.id _)).comp (down A (.id _)) = .id _ := by
  apply line_ext
  rw [upper]
  exact Hom.ext fun x => Subtype.ext (Prod.ext
    (Hom.at (represents A.projection (.id _)).symm x) (Hom.at (lower A (.id _)) x))

theorem inverse_right : (down A (.id _)).comp (up A (.id _)) = .id _ := by
  have h : (line A).comp ((down A (.id _)).comp (up A (.id _))) = line A := by
    apply line_ext
    rw [lower]
    have e : toLine A.projection (up A (.id _)) = assemble A (.id _) :=
      upper A (.id _)
    rw [e]
    rfl
  exact Hom.ext fun x => Subtype.ext (Prod.ext rfl (Hom.at h x))

def action := Sec.extend A.projection (insert A)

theorem constant_map :
    (down A (.id _)).comp (LineTest.constant A.projection) = action A := by
  have h : (line A).comp ((down A (.id _)).comp (LineTest.constant A.projection)) =
      (LineTest.constant A.d.p).comp (point A) := by
    apply line_ext
    rw [lower,to_constant]
    have e : toLine A.projection (LineTest.constant A.projection) =
        fst A.total intervalObject := to_constant A.projection (.id _)
    rw [e]
  exact Hom.ext fun x => Subtype.ext (Prod.ext rfl (Hom.at h x))

/-- Computing vertical lines after pulling a display to its name agrees
with pulling back the vertical-line display computed at the universe. -/
def lineIso : Reedy.obj (vertical A.projection) ≅ Reedy.obj (lines A).total where
  hom := map (down A (.id _))
  inv := map (up A (.id _))
  hom_inv_id := congrArg map (inverse_left A)
  inv_hom_id := congrArg map (inverse_right A)

theorem lines_iff : Nonempty (iNull A).Value ↔ Levelwise (LineTest.constant A.projection) := by
  let C := lines A
  let F : Display admissible.{u} :=
    ⟨_,_,sum A.d.p (paths C.d).q,sum_fib A.d.ok (paths_valid C.d).endpoints⟩
  have h := Fibers.equiv_iff (p:=A.d.p) (q:=C.d.p) (a:=A.name) (b:=C.name)
    (insert A) A.d.ok (paths_valid C.d) (paths_valid F)
  let e : CategoryTheory.Arrow.mk (map (LineTest.constant A.projection)) ≅
      CategoryTheory.Arrow.mk (map (action A)) :=
    CategoryTheory.Arrow.isoMk (Iso.refl _) (lineIso A) (congrArg map (constant_map A).symm)
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  refine h.trans ?_
  unfold Levelwise
  rw [← c.weak]
  exact ((weakEquivalences _).arrow_mk_iso_iff e).symm

variable {G : World.{u}} (T : Fam G.lock)

/-- Both equivalence tests at any stage, with the original split names. -/
theorem detects {D : World.{u}} (q : Arr D G) :
    Nonempty ((criterion (G:=G) T).pull q).Value ↔
    Nonempty ((iNull (T.pull G.unit)).pull q).Value := by
  rw [← reindex, lines_iff]
  have h : World.Relative.family (G:=D) (T.pull (freeze (G:=D) (D:=G) q)) =
      (T.pull G.unit).pull q :=
    congrArg (Family.mk T.d) (congrArg T.name.comp (unit_natural q))
  rw [← h]
  exact LineTest.detects_after (D:=D) T q

def implication (A C : TypeOver W) := TypeOver.pi A (C.pull A.projection)

/-- Apply the comparison to the generic witness of counit equivalence. -/
def toLines : Field (criterion (G := G) T) (iNull (T.pull G.unit)) :=
  let C := criterion (G := G) T
  ((detects (G := G) (D := G.extend C) T (proj C)).mp ⟨top C⟩).some

/-- Apply the converse at the generic witness of interval nullity. -/
def fromLines : Field (iNull (T.pull G.unit)) (criterion (G := G) T) :=
  let N := iNull (T.pull G.unit)
  ((detects (G := G) (D := G.extend N) T (proj N)).mpr ⟨top N⟩).some

/-- GWB Axiom 6, from counit equivalence to interval nullity. -/
theorem forward : Nonempty (implication (criterion (G:=G) T) (iNull (T.pull G.unit))).Value :=
  ⟨Split.lam (toLines (G := G) T)⟩

/-- Converse using the universal witness of interval nullity. -/
theorem backward : Nonempty (implication (iNull (T.pull G.unit)) (criterion (G:=G) T)).Value :=
  ⟨Split.lam (fromLines (G := G) T)⟩

end World.Detection
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
