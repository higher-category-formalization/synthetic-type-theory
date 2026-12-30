import Diagrams.Interval
import FamilyTransfer.Typed.Diagrams

/-!
# Arrows between diagrams (RS 6.2)

An arrow of functions is a map A × Δ[1] → B with two given endpoints.
The comparison with fixed-boundary terms uses the actual Foundation
boundary inclusion. The parameter A and target B are unrestricted.
-/
namespace RSTT.Simplicial.Transfer.Geometric
open Double Families
universe u v w

variable {m : Nat} {A : Double.{u}} {B : Double.{v}} {D : Double.{w}}

structure Directed (F G : Hom A B) where
  run : Hom (prod A intervalObject) B
  src : run.comp (pinAt A 0) = F
  tgt : run.comp (pinAt A 1) = G

namespace Directed
variable {F G : Hom A B}

@[ext] theorem ext {a b : Directed F G} (e : a.run = b.run) : a = b := by
  cases a; cases b; cases e; rfl

def refl (F : Hom A B) : Directed F F :=
  ⟨F.comp (fst _ _), rfl, rfl⟩

def pre (α : Directed F G) (L : Hom D A) : Directed (F.comp L) (G.comp L) :=
  ⟨α.run.comp (over L intervalObject), Hom.ext fun z => Hom.at α.src (L.app z),
    Hom.ext fun z => Hom.at α.tgt (L.app z)⟩

def post (α : Directed F G) (R : Hom B D) : Directed (R.comp F) (R.comp G) :=
  ⟨R.comp α.run, congrArg (Hom.comp R) α.src, congrArg (Hom.comp R) α.tgt⟩

abbrev edge := embed Faces.endpoints.incl
abbrev ends := horiz (Faces.subset (fun _ : Fin 2 => True))
abbrev rim := horizontal (Faces.into (fun _ : Fin 2 => True))
abbrev toLine := horizontal (Simplex.iso 1).inv
abbrev fromLine := horizontal (Simplex.iso 1).toMap
abbrev toEnds := horizontal Faces.endpoints.comparison.inv
abbrev fromEnds := horizontal Faces.endpoints.comparison.toMap

private theorem either (j : Fin 2) : j = 0 ∨ j = 1 :=
  (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) j

def frozen (m : Nat) (i : Fin 2) : ends.level m 0 :=
  ⟨constAt i, by
    rcases either i with rfl|rfl
    · exact ⟨1,trivial,fun _ => by change (0 : Fin 2) ≠ 1; decide⟩
    · exact ⟨0,trivial,fun _ => by change (1 : Fin 2) ≠ 0; decide⟩⟩

theorem constant {n : Nat} (a : ends.level m n) :
    ∃ i, a.val = constAt i := by
  obtain ⟨k,_,h⟩ := a.property
  rcases either k with rfl|rfl
  · exact ⟨1,Arrow.ext fun i => (either (a.val i)).resolve_left (h i)⟩
  · exact ⟨0,Arrow.ext fun i => (either (a.val i)).resolve_right (h i)⟩

def prescribe (F G : Hom A B) : Hom (prod A ends) B where
  app z := if z.2.val 0 = 0 then F.app z.1 else G.app z.1
  nat a b z := by
    have h : ((ends.pull a b z.2).val 0) = z.2.val 0 := by
      obtain ⟨i,e⟩ := constant z.2
      change z.2.val (a 0) = _
      rw [e]
      rfl
    change (if (ends.pull a b z.2).val 0 = 0 then F.app (A.pull a b z.1)
      else G.app (A.pull a b z.1)) = _
    rw [h]
    split
    · exact F.nat a b z.1
    · exact G.nat a b z.1

theorem boundary (α : Directed F G) : α.run.comp (base A rim) = prescribe F G := by
  apply Hom.ext
  intro m n z
  change α.run.app (z.1,z.2.val) = if z.2.val 0 = 0 then F.app z.1 else G.app z.1
  obtain ⟨i,e⟩ := constant z.2
  rw [e]
  rcases either i with rfl|rfl
  · exact Hom.at α.src _
  · exact Hom.at α.tgt _

def data (F G : Hom A B) := curry ((prescribe F G).comp (base A toEnds))
abbrev Arrows (F G : Hom A B) := Diagrams.Fill edge (data F G)

/-- Move the ordinal arrow to the shape with the same two endpoints. -/
def term (α : Directed F G) : Arrows F G := by
  refine Diagrams.asFill ⟨curry (α.run.comp (base A toLine)), ?_⟩
  have e : (α.run.comp (base A toLine)).comp (base A edge) =
      (prescribe F G).comp (base A toEnds) := by
    rw [← α.boundary]
    rfl
  exact congrArg curry e

theorem post_term (α : Directed F G) (R : Hom B D) :
    (term (α.post R)).map = (postAt (geo (simplex 1)) R).comp (term α).map :=
  curry_post R (α.run.comp (base A toLine))

theorem pre_term (α : Directed F G) (L : Hom D A) :
    (term (α.pre L)).map = (term α).map.comp L :=
  curry_pre L (α.run.comp (base A toLine))

def ofTerm (a : Arrows F G) : Directed F G := by
  have h : (uncurry a.map).comp (base A edge) =
      (prescribe F G).comp (base A toEnds) :=
    (congrArg uncurry (Diagrams.asLift a).lies).trans (uncurry_curry _)
  have e : ((uncurry a.map).comp (base A fromLine)).comp (base A rim) = prescribe F G := by
    apply Hom.ext
    intro m n z
    exact (Hom.at h (z.1,fromEnds.app z.2)).trans
      (congrArg (prescribe F G).app (Prod.ext rfl (Faces.endpoints.comparison.left z.2)))
  refine ⟨(uncurry a.map).comp (base A fromLine), ?_, ?_⟩
  · exact Hom.ext fun {m n} z => Hom.at e (n := n) (z,frozen m 0)
  · exact Hom.ext fun {m n} z => Hom.at e (n := n) (z,frozen m 1)

theorem ofTerm_term (α : Directed F G) : ofTerm (term α) = α := by
  apply ext
  change (uncurry (curry (α.run.comp (base A toLine)))).comp (base A fromLine) = _
  rw [uncurry_curry]
  exact Hom.ext fun z => congrArg α.run.app (Prod.ext rfl ((Simplex.iso 1).left z.2))

theorem term_ofTerm (a : Arrows F G) : term (ofTerm a) = a := by
  apply Sec.ext
  have e : ((uncurry a.map).comp (base A fromLine)).comp (base A toLine) = uncurry a.map :=
    Hom.ext fun z => congrArg (uncurry a.map).app (Prod.ext rfl ((Simplex.iso 1).right z.2))
  exact (congrArg curry e).trans (curry_uncurry _)

end Directed
end RSTT.Simplicial.Transfer.Geometric
