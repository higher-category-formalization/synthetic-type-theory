import HornLifts

/-! Downstream checks on all cells, restrictions, and uniqueness in families. -/

open CategoryTheory MonoidalCategory MonoidalClosed SSet HigherToposTheory
open RSTT.Grothendieck RSTT.Grothendieck.HornLifts.Diagrams

universe u
noncomputable section

variable {B S : SSet.{u}} {J K L : SSet.{u+1}}

/-- Test the combined parameter, then recover its unique marked diagram. -/
example (f : J ⟶ (ihom K).obj (slice B.op)) :
    Subcomplex.range f ≤ allowedDiagrams B.op K ↔
    ∃! g : K ⊗ J ⟶ Straightening.Cocart B, g ≫ toSlice B = uncurry f :=
  (diagrams_iff f).trans (marked_lift (uncurry f)).symm

/-- The classifier of the restricted diagram agrees with the restriction
of any classifier of the original diagram. -/
example {f : K ⟶ slice B.op} {d : K ⟶ Straightening.FunCat B}
    (h : Represents f d) (i : L ⟶ K) {e : L ⟶ Straightening.FunCat B}
    (q : Represents (i ≫ f) e) : AreHomotopic e (i ≫ d) :=
  q.unique (h.precomp i)

/-- First pull back on the base and then vary the diagram parameter. -/
example {f : K ⟶ slice B.op} (h : Allowed f) (t : S ⟶ B) (i : J ⟶ K) :
    ∃ (d : K ⟶ Straightening.FunCat B) (g : K ⟶ preserving B.op),
      Represents f d ∧ g ≫ forgetToSlice B.op = f ∧
      Represents (i ≫ g ≫ preservingPullback t ≫ forgetToSlice S.op)
        (i ≫ d ≫ Straightening.restrict t) := by
  obtain ⟨d,hd⟩ := (represents_iff f).2 h
  obtain ⟨g,hg,h'⟩ := hd.reindex t
  exact ⟨d,g,hd,hg,h'.precomp i⟩

/-- The ordinary classification followed by forgetting restricts to the
image subcomplex, for every parameter. -/
example (d : J ⟶ (ihom K).obj (Straightening.FunCat B)) :
    Allowed (uncurry (d ≫ (ihom K).map (Straightening.unstraightenFunctor B ≫ toSlice B))) := by
  rw [← classifyDiagrams_forget, ← Category.assoc, ← diagrams_iff]
  intro n _ h
  rcases h with ⟨t,rfl⟩
  exact ((d ≫ classifyDiagrams B K).app n t).2

open scoped Simplicial

/-- The forbidden diagonal cannot be connected to an admissible
diagram even by a path in the unrestricted core. -/
example (v : (unrestrictedCore Interval.I.{u} Δ[1]) _⦋0⦌)
    (e : Edge (diagramPoint Interval.allSectionEdge.val) v) :
    ¬ Selected _ _ v := by
  intro h
  exact Interval.proper ((diagramPoint_iff _).mp ((selected_edge_iff e).mpr h)).exists

/-- Any comparison path to a classifiable diagram identifies a new
fiber that is again a contractible Kan complex. -/
example (a b : (unrestrictedCore B.op K) _⦋0⦌) (e : Edge a b)
    (h : Nonempty ((classifierFiber a) _⦋0⦌)) :
    (classifierFiber b).KanComplex ∧ IsWeaklyContractible (classifierFiber b) :=
  fiber_contractible b ((selected_edge_iff e).mp ((fiber_nonempty_iff a).mp h))

/-- Extend prescribed classifier data along any monomorphism. -/
example (z : J ⟶ unrestrictedCore B.op K)
    (h : ∀ t : J _⦋0⦌, Nonempty ((classifierFiber (z.app _ t)) _⦋0⦌))
    (i : L ⟶ J) [Mono i]
    (g : L ⟶ Limits.pullback (SimplicialMappingPath.target (coreToAll B K)) z)
    (p : g ≫ choicesOver z = i) :
    ∃ k : J ⟶ Limits.pullback (SimplicialMappingPath.target (coreToAll B K)) z,
      i ≫ k = g ∧ k ≫ choicesOver z = 𝟙 J := by
  have r := (choicesOver_iff z).mpr (fun t => (fiber_nonempty_iff _).mp (h t))
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at r
  let sq : CommSq g i (choicesOver z) (𝟙 J) := ⟨p.trans (Category.comp_id _).symm⟩
  obtain ⟨a⟩ := ((r i (show Mono i from inferInstance)).sq_hasLift sq).exists_lift
  exact ⟨a.l,a.fac_left,a.fac_right⟩

/-- Recover the previous classification criterion using the actual
mapping-path fibers. -/
example (f : K ⟶ slice B.op) :
    (∃ d : K ⟶ Straightening.FunCat B, Represents f d) ↔
    ∃! g : K ⟶ unrestricted B.op,
      g ≫ fullInclusion B.op = f ∧ Nonempty ((classifierFiber (diagramPoint g)) _⦋0⦌) ∧
      (classifierFiber (diagramPoint g)).KanComplex ∧
      IsWeaklyContractible (classifierFiber (diagramPoint g)) :=
  (represents_iff f).trans (ambient_fiber f)

/-- The geometric lift space alone excludes the diagonal. -/
example : IsEmpty ((liftFiber (diagramPoint Interval.allSectionEdge.{u}.val)) _⦋0⦌) := by
  refine ⟨fun x => ?_⟩
  exact Interval.proper ((diagramPoint_iff _).mp ((liftFiber_iff _).mp ⟨x⟩)).exists

/-- Geometric and standard classifier choices agree over every family,
even if the edge test can fail at some of its vertices. -/
example (z : J ⟶ unrestrictedCore B.op K) :
    simplicialGeometricWeakEquivalences (compareFibers z) ∧
    compareFibers z ≫ liftsOver z = choicesOver z ∧
    (trivialKanFibrations (liftsOver z) ↔ trivialKanFibrations (choicesOver z)) :=
  ⟨compareFibers_weak _,compareFibers_over _,(liftsOver_iff _).trans (choicesOver_iff _).symm⟩
