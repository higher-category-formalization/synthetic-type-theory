import OpenModels.Instantiation
import OpenModels.ShapeProducts

/-!
# Realizing varying displays over a shape

Supply a variable b : K → X with any external diagram s, and form
the family Y(b(t)) at a fresh point t. Choosing X to be the point
set of K and s its identity diagram recovers arbitrary families.
-/
namespace RSTT.OpenSemantics.Graph.ShapeDisplay
open OpenOrdinary Interpretation Simplicial Simplicial.OpenSegal
open Relative (push)
open Transfer Instance ShapeProducts
universe u v w
variable {M : Interpretation.{u} sig}
  {I : Cube sig} (K : Shape I)

noncomputable section

def diagram : IsType start .nil (.diagram K (.domain 0)) :=
  Diagram.form K (.domainF 0 wf)

def display : IsType (start.over K) ((Ctx.snoc .nil (.diagram K (.domain 0))).ps .weaken)
    (.depSym 0 (Tm.var 0).openSection) :=
  .fiberF (diagram K).newest.openSection

variable (X : Type v) (Y : X → Type w) (s : Diagrams M K X)

def diagramCode : Obs M (assignLift X Y) :=
  sectionOf (K := K) fun x hx => Display.input 0 ⟨s x hx⟩

theorem diagramValid :
    Valid start (.snoc .nil (.diagram K (.domain 0))) Fin.elim0
      (push (empty M (assignLift X Y)) (diagramCode K X Y s))
      (push (empty M (assignLift X Y)) (diagramCode K X Y s)) := by
  have b : Good (n := 0) Fin.elim0 (empty M (assignLift X Y))
      (empty M (assignLift X Y)) (.domain 0) := trivial
  refine (valid M (assignLift X Y)).extend (b.diagram K) ?_
  apply rel_diagram.mpr
  intro x hx
  rw [diagramCode, sectionOf_at _ x hx]
  exact ⟨⟨s x hx⟩,rfl,rfl⟩

variable (ok : M.Models theory)

/-- A comparison over each point, specializing the open family at s. -/
def comparison (x : Val M.Carrier) (hx : M.Contains K x) :
    Comparison (formed ok ((diagramValid K X Y s).over hx) (display K)).per (Y (s x hx)) := by
  let a := Display.specialized (M := M) (G := assignLift X Y)
    (ρ := push (Fin.elim0 : M.Env 0) x)
    (γ := push (empty M (assignLift X Y)) (diagramCode K X Y s))
    (a := (Tm.var 0).openSection) 0 ⟨s x hx⟩
    (by
      simp only [Tm.openSection, term, term_ps]
      exact sectionOf_at _ x hx)
    (formed ok ((diagramValid K X Y s).over hx) (display K)).per
  exact a.along ULift.up ⟨ULift.down, fun _ => rfl, fun _ => rfl⟩

/-- Arbitrary parameters pulled back along a diagram with values in X. -/
def along (f : ∀ x hx, Inverse (hornRestriction ok (Y (s x hx)))) :
    Inverse (hornRestriction ok ((x : Val M.Carrier) → (hx : M.Contains K x) → Y (s x hx))) :=
  restrictionProduct ok (diagramValid K X Y s) (diagram K).extend (display K)
    (Z := fun x hx => Y (s x hx)) (comparison K X Y s ok) f

variable (Z : (x : Val M.Carrier) → M.Contains K x → Type w)
  (f : ∀ x hx, Inverse (hornRestriction ok (Z x hx)))

def product :
    Inverse (hornRestriction ok ((x : Val M.Carrier) → (hx : M.Contains K x) → Z x hx)) :=
  along K {x // M.Contains K x} (fun x => Z x.val x.property)
    (fun x hx => ⟨x,hx⟩) ok f

theorem product_at
    (d : Diagrams M horn₂₁ ((x : Val M.Carrier) → (hx : M.Contains K x) → Z x hx))
    (x : Val M.Carrier) (hx : M.Contains K x) :
    (fun t h => (product K ok Z f).inv d t h x hx) =
      (f x hx).inv (fun t h => d t h x hx) :=
  let A := {t // M.Contains K t}
  let F := fun t : A => Z t.val t.property
  let identity : Diagrams M K A := fun t h => ⟨t,h⟩
  restrictionProduct_at ok (diagramValid K A F identity) (diagram K).extend (display K)
    (Z := Z) (comparison K A F identity ok) f d x hx

end
end RSTT.OpenSemantics.Graph.ShapeDisplay
