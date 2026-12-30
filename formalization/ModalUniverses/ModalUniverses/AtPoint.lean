import ModalUniverses.Absolute
import ModalSTT.Stability

/-!
The actual counit at a point of a dependent context. Keep the original
factorization at the display and pull its introduction to the point.
-/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4800

namespace World.AtPoint
open Lock Rules OpenCodes.Geometry
open RSTT.Simplicial.Split.Parameter RSTT.RezkComparison RSTT.FlatCriterion

variable (A : Fam (empty.{u}).lock)

abbrev fiber := (A.pull empty.unit).total

theorem closed (T : Fam empty.{u}) : Fib (terminalMap T.total) := by
  have e : T.projection = terminalMap T.total :=
    Hom.ext fun _ => ULift.ext (Subsingleton.elim _ _)
  rw [← e]
  exact TypeOver.projection_fib T

def replacement : Flat (fiber A) where
  total := (empty.boxTy A).total
  unit := empty.includeAt A
  drop := terminalMap _
  triangle := rfl
  mono := ((plain A.d).toIntroduction.square (empty.name A.name)).flip.mono_fst_of_mono
    (plain A.d).mono
  weak := (plain A.d).toIntroduction.universal (plain A.d).source
    (plain A.d).target (empty.name A.name)
  fib := closed (empty.boxTy A)

def comparison : Hom (replacement A).total (fiber A) :=
  Sec.extend (proj (empty.boxTy A)) (empty.counit A)

theorem beta : (comparison A).comp (replacement A).unit = OpenCodes.Geometry.forget (fiber A) := by
  apply Hom.ext
  intro m n z
  refine Subtype.ext (Prod.ext rfl ?_)
  exact Hom.at (empty.counit_intro A) z

variable {G : World.{u}} (T : Fam G.lock) (x : Arr empty G)

abbrev localType := T.pull (freeze (G:=empty) (D:=G) x)

abbrev localFiber := fiber (localType T x)

/-- The value in the original display after restricting the context. -/
theorem evaluates :
    (Sec.var T.d.p ((localType T x).name.comp empty.unit)).map.comp
      (comparison (localType T x)) =
        (G.counit T).map.comp (raiseBox (G:=empty) (D:=G) x T) :=
  counit_reindex (G:=empty) (D:=G) x T

theorem test : Levelwise (comparison (localType T x)) ↔ INull (localFiber T x) :=
  null_iff (closed ((localType T x).pull empty.unit)) (replacement _) (beta _)

theorem groupoidal : Levelwise (comparison (localType T x)) ↔
    GroupoidAxes.GroupoidalCSS (Reedy.obj (localFiber T x)) :=
  groupoidal_iff (closed ((localType T x).pull empty.unit)) (replacement _) (beta _)

theorem discrete : Levelwise (comparison (localType T x)) ↔
    Nonempty (Classified.interpretation (RSTT.FlatCriterion.fibrant
      (closed ((localType T x).pull empty.unit))) (Segal.discreteForm Classified.baseForm)).Value :=
  discrete_iff (closed ((localType T x).pull empty.unit)) (replacement _) (beta _)

abbrev criterion {G : World.{u}} (T : Fam G.lock) :=
  equivalent (G.boxTy T) (T.pull G.unit) (G.counit T)

private theorem compare {W V : Double.{u}} {B C : Display admissible.{u}}
    (q : Hom V W) (a : Hom W B.V) (b : Hom W C.V)
    (f : Sec C.p (b.comp (Sec.drop B.p a))) {a' : Hom V B.V} {b' : Hom V C.V}
    (g : Sec C.p (b'.comp (Sec.drop B.p a')))
    (ea : a' = a.comp q) (eb : b' = b.comp q)
    (e : g.map = f.map.comp (liftAlong B.p q ea)) :
    equivalent ⟨B,a'⟩ ⟨C,b'⟩ g = (equivalent ⟨B,a⟩ ⟨C,b⟩ f).pull q := by
  subst a' b'
  have eq : g = f.pull (lift B.p a q) := Sec.ext e
  rw [eq]
  exact Pasting.equivalent_pull ⟨B,a⟩ ⟨C,b⟩ f q

theorem reindex {D : World.{u}} (q : Arr D G) :
    criterion (G:=D) (T.pull (freeze (G:=D) (D:=G) q)) = (criterion (G:=G) T).pull q :=
  compare (B:=(G.boxTy T).d) (C:=T.d) q (G.name T.name) (T.name.comp G.unit) (G.counit T)
    (D.counit (T.pull (freeze (G:=D) (D:=G) q))) (name_pull (G:=D) (D:=G) q T.name)
    (congrArg T.name.comp (unit_natural (G:=D) (D:=G) q)) (counit_reindex (G:=D) (D:=G) q T)

def resolved {G : World.{u}} (T : Fam G.lock) : Hom (G.boxTy T).total (T.pull G.unit).total :=
  Sec.extend (proj (G.boxTy T)) (G.counit T)

/-- The map from the annotated extension at the original, unresolved
presheaf. Its formula does not mention the chosen replacement. -/
def unresolved {G : World.{u}} (T : Fam G.lock) : Hom (G.scope T).obj (T.pull G.unit).total :=
  Sec.extend (pop (G:=G) T) ⟨(OpenCodes.Geometry.forget T.d.E).comp
    (Sec.var (flatMap T.d.p) (G.name T.name)).map, by
      have h : T.d.p.comp (OpenCodes.Geometry.forget T.d.E) =
          (OpenCodes.Geometry.forget T.d.V).comp (flatMap T.d.p) :=
        Hom.ext fun {m n} z => T.d.p.nat (⟨fun _ => 0, fun _ => Fin.le_refl 0⟩ :
          Transfer.Arrow m 0) (.id n) z
      refine (congrArg (fun k => Hom.comp k (Sec.var (flatMap T.d.p) (G.name T.name)).map) h).trans ?_
      exact (congrArg (OpenCodes.Geometry.forget T.d.V).comp
        (Sec.var (flatMap T.d.p) (G.name T.name)).lies).trans
          (congrArg (fun k => Hom.comp k (pop (G:=G) T)) (forget_name G T.name))⟩

theorem computes :
    (resolved (G:=G) T).comp (G.includeAt T) = unresolved (G:=G) T :=
  Hom.ext fun z => Subtype.ext (Prod.ext rfl (Hom.at (G.counit_intro T) z))

theorem overContext :
    Nonempty (criterion (G:=G) T).Value ↔ Levelwise (resolved (G:=G) T) := by
  let D := G.boxTy T
  let C := T.pull G.unit
  let F : Display admissible.{u} :=
    ⟨_,_,sum D.d.p (paths C.d).q,sum_fib D.d.ok (paths_valid C.d).endpoints⟩
  exact Fibers.equiv_iff (p:=D.d.p) (q:=C.d.p) (a:=D.name) (b:=C.name)
    (G.counit T) D.d.ok (paths_valid C.d) (paths_valid F)

theorem criterion_iff :
    Nonempty (criterion (G:=empty) A).Value ↔ Levelwise (comparison A) :=
  overContext (G:=empty) A

theorem atPoint :
    Nonempty ((criterion (G:=G) T).pull x).Value ↔ INull (localFiber T x) := by
  rw [← reindex (D:=empty) (G:=G) T x]
  exact (criterion_iff _).trans (test T x)

theorem independent :
    Nonempty (criterion (G:=G) T).Value ↔ Levelwise (unresolved (G:=G) T) := by
  have h : Levelwise (G.includeAt T) := (plain T.d).toIntroduction.universal
    (plain T.d).source (plain T.d).target (G.name T.name)
  rw [overContext, ← computes]
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  unfold Levelwise at *
  rw [← c.weak,← weakEquivalence_iff] at h
  rw [← c.weak,← weakEquivalence_iff,← weakEquivalence_iff]
  change WeakEquivalence (map (resolved (G:=G) T)) ↔
    WeakEquivalence (map (G.includeAt T) ≫ map (resolved (G:=G) T))
  constructor
  · intro e
    infer_instance
  · intro e
    exact weakEquivalence_of_precomp_of_fac (show map (G.includeAt T) ≫ map (resolved (G:=G) T) =
      map (G.includeAt T) ≫ map (resolved (G:=G) T) from rfl)

end World.AtPoint
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
