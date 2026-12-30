import CategoryUniverse

/-! Applications of the external comparison to split diagram codes. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet HigherToposTheory
open RSTT.Grothendieck RSTT.Grothendieck.HornLifts.Diagrams
open RSTT.CategoryUniverse.Diagrams
open RSTT.Simplicial.SpaceBridge
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u
noncomputable section

variable {A B : SSet.{u}} {J L T : SSet.{u+1}}

/-- A split name for the original diagram works simultaneously after
base change and substitution in the diagram parameter. -/
example (f : L ⟶ slice B.op) (h : Allowed f) (j : A ⟶ B) (i : T ⟶ L) :
    ∃ (s : Code B L) (g : L ⟶ preserving B.op), Represents f (readCode s) ∧
      g ≫ forgetToSlice B.op = f ∧
      Represents (i ≫ g ≫ preservingPullback j ≫ forgetToSlice A.op)
        (readCode (B := A) (L := T)
          (((precompose (Straightening.lift.map j)).comp s).comp (onContext i))) := by
  obtain ⟨s,e⟩ := (code_iff f).mpr h
  obtain ⟨g,hg,t⟩ := code_reindex e j
  exact ⟨s,g,e,hg,code_substitute t i⟩

/-- After substitution the chosen name agrees with every other
representative up to homotopy in the split row. -/
example {f : L ⟶ slice B.op} {s : Code B L} {s' : Code B T} (i : T ⟶ L)
    (h : Represents f (readCode s)) (e : Represents (i ≫ f) (readCode s')) :
    AreHomotopic (Transport.row s') (i ≫ Transport.row s) := by
  change AreHomotopic _ (Transport.row (s.comp (onContext i)))
  exact code_unique (s := s') (s' := s.comp (onContext i)) e (code_substitute h i)

/-- Start with no compatible names, just pointwise inhabitants of
the independent geometric lifting spaces. Obtain one coherent name
over the entire product and an actual interval path. -/
example (z : T ⟶ unrestrictedCore B.op L)
    (h : ∀ t : T _⦋0⦌, Nonempty ((liftFiber (z.app _ t)) _⦋0⦌)) :
    ∃ (a : Code B (L ⊗ T)) (p : T ⟶ SimplicialMappingPath.paths (unrestrictedCore B.op L)),
      uncurry (p ≫ arrowEndpoint _ 0 ≫ projectionRow B L) = Transport.row a ≫ toAll B ∧
      p ≫ arrowEndpoint _ 1 = z := by
  obtain ⟨a,p,w,e⟩ := (familyCode_iff z).mpr fun t => (liftFiber_iff _).mp (h t)
  exact ⟨a,p,w.trans (readCode_toAll a).symm,e⟩

/-- Prescribe both classifier and path over a subcomplex. -/
example (z : T ⟶ unrestrictedCore B.op L)
    (h : trivialKanFibrations (liftsOver z)) (i : J ⟶ T) [Mono i]
    (a : J ⟶ pullback (SimplicialMappingPath.target (toAllCore B L)) z)
    (e : a ≫ rowChoices z = i) :
    ∃ b : T ⟶ pullback (SimplicialMappingPath.target (toAllCore B L)) z,
      i ≫ b = a ∧ b ≫ toLifts z ≫ liftsOver z = 𝟙 T := by
  have r := (rowChoices_iff z).mpr ((liftsOver_iff z).mp h)
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at r
  let sq : CommSq a i (rowChoices z) (𝟙 T) := ⟨e.trans (Category.comp_id _).symm⟩
  obtain ⟨w⟩ := ((r i (show Mono i from inferInstance)).sq_hasLift sq).exists_lift
  exact ⟨w.l,w.fac_left,by rw [toLifts_over,w.fac_right]⟩

/-- Inhabitance of the geometric lifting space implies that the
split-row classifier has a contractible space of choices. -/
example (f : L ⟶ unrestricted B.op)
    (h : Nonempty ((liftFiber (diagramPoint f)) _⦋0⦌)) :
    (rowFiber f).KanComplex ∧ IsWeaklyContractible (rowFiber f) :=
  rowFiber_contractible ((rowFiber_iff f).mpr
    ((diagramPoint_iff f).mp ((liftFiber_iff _).mp h)))
