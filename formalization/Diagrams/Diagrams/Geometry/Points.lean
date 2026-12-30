import Diagrams.Display
import Foundation.RSTT.Ordinary.BaseChange

/-!
# Geometric contexts and their substitutions

The ordinary base B includes all face assumptions. An element at a
representable rectangle is a point assignment satisfying precisely
those assumptions at that stage.
-/
namespace RSTT.Simplicial.Families
open Transfer Transfer.Double Ordinary Interpretation
universe u v w
variable {n k l : Nat} {B : Base theory.bare n} {U : Base theory.bare k} {V : Base theory.bare l}
  {I : Cube sig} {D : Shape I} {s t : Point sig n}

abbrev geo (D : Shape I) := horiz (shape D)
abbrev embed {C : Shape I} (i : Shape.Inclusion theory C D) :=
  horizontal (inclusion i)

def points (B : Base theory.bare n) : Double where
  level m _ := {ρ : (chain m).Env n // (chain m).Assigns B.cube ρ ∧
    (chain m).Satisfies ρ B.faces}
  pull a _ z := ⟨fun i => shift a (z.val i),fun i => shift_sorted a (z.property.1 i),
    fun p hp => shift_test a _ p (z.property.2 p hp)⟩
  id z := Subtype.ext (funext fun i => shift_id (z.val i))
  comp a _ b _ z := Subtype.ext (funext fun i => shift_comp a b (z.val i))

theorem trueAt {m d : Nat} (z : (points B).level m d) {p : Tope sig n}
    (h : Holds B p) : (chain m).test z.val p :=
  (chain_models m).sound h.proof z.property.1 z.property.2

def coordinates (hs : Typed B.cube s I) (h : Holds B (D.atPoint s)) :
    Hom (points B) (geo D) where
  app {m _d} z := ⟨(chain m).eval z.val s, (z.property.1.atPoint hs D).mp (trueAt z h)⟩
  nat a _ z := Subtype.ext (shift_eval a z.val s).symm

theorem pointEq (hs : Typed B.cube s I) (ht : Typed B.cube t I)
    (u : Holds B (D.atPoint s)) (v : Holds B (D.atPoint t)) (e : Holds B (.eq s t)) :
    coordinates hs u = coordinates ht v :=
  Hom.ext fun z => Subtype.ext (trueAt z e)

variable {ρ : PSub sig n k} {τ : PSub sig k l}

def substitute (e : BaseMap B U ρ) : Hom (points U) (points B) where
  app {m _d} z := ⟨(chain m).pull z.val ρ, z.property.1.pull e.typed, by
    intro p hp
    obtain ⟨j⟩ := Slot.of_mem hp
    exact ((chain m).test_subst _ _ p).mp (trueAt z (e.faces p j))⟩
  nat a _ z := Subtype.ext (funext fun i => (shift_eval a z.val (ρ i)).symm)

theorem substitute_id (w : WF B.cube B.faces) :
    substitute (BaseMap.id (B := B) w) = .id _ := rfl

theorem substitute_comp (e : BaseMap B U ρ) (f : BaseMap U V τ) :
    substitute (e.comp f) = (substitute e).comp (substitute f) := by
  apply Hom.ext
  intro m d z
  exact Subtype.ext (funext fun i => (chain m).eval_subst _ _ (ρ i))

theorem point_substitution (e : BaseMap B U ρ)
    (hs : Typed B.cube s I) (h : Holds B (D.atPoint s))
    (h' : Holds U (D.atPoint (s.subst ρ))) :
    coordinates (hs.subst e.typed) h' = (coordinates hs h).comp (substitute e) := by
  apply Hom.ext
  intro m d z
  exact Subtype.ext ((chain m).eval_subst _ _ s)

/-- The context of a fresh point in a shape is a product. -/
def enter (B : Base theory.bare n) (D : Shape I) :
    Hom (prod (points B) (geo D)) (points (B.over D)) where
  app {m _d} z := by
    let r : (chain m).Env (n+1) := Fin.cases z.2.val z.1.val
    have a : (chain m).Assigns (B.over D).cube r := by
      intro i
      cases i using Fin.cases
      · exact z.2.property.1
      · exact z.1.property.1 _
    refine ⟨r, a, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact (a.atPoint (.var 0) D).mpr z.2.property
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact ((chain m).test_subst _ _ q).mpr (z.1.property.2 q hq)
  nat _ _ _ := Subtype.ext (funext fun i => by cases i using Fin.cases <;> rfl)

def split (B : Base theory.bare n) (D : Shape I) (w : WF B.cube B.faces) :
    Hom (points (B.over D)) (prod (points B) (geo D)) :=
  pair (substitute (.enter w D)) (coordinates (.var 0) (bySlot (BaseMap.enter (B := B) w D).wf .here))

theorem split_enter (w : WF B.cube B.faces) :
    (split B D w).comp (enter B D) = .id _ := rfl

theorem enter_split (w : WF B.cube B.faces) :
    (enter B D).comp (split B D w) = .id _ :=
  Hom.ext fun _ => Subtype.ext (funext fun i => by cases i using Fin.cases <;> rfl)

theorem substitute_enter (e : BaseMap B U ρ) :
    (substitute (e.over D)).comp (enter U D) =
      (enter B D).comp (over (substitute e) (geo D)) := by
  apply Hom.ext
  intro m d z
  apply Subtype.ext
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact (chain m).eval_subst ((enter U D).app z).val .weaken (ρ i)

/-- An inclusion is monic at every stage and therefore on all generalized points. -/
theorem mono {C : Shape I} (i : Shape.Inclusion theory C D)
    {W : Double.{u}} {f g : Hom W (geo C)} (e : (embed i).comp f = (embed i).comp g) :
    f = g :=
  Hom.ext fun z => Subtype.ext (show ((embed i).app (f.app z)).val =
    ((embed i).app (g.app z)).val from congrArg Subtype.val (Hom.at e z))

/-- Keep the full ordinary parameter in the comparison. -/
theorem pointOn {C : Shape I} (i : Shape.Inclusion theory C D)
    {W : Double.{u}} {f g : Hom W (geo C)} (e : (embed i).comp f = (embed i).comp g)
    {P : Double.{v}} {E : Double.{w}} {p : Hom E P} {a : Hom (prod W (geo C)) P}
    (x : Sec p a) :
    a.comp (pair (.id _) f) = a.comp (pair (.id _) g) ∧
      HEq (x.pull (pair (.id _) f)) (x.pull (pair (.id _) g)) := by
  cases mono i e
  exact ⟨rfl, HEq.rfl⟩

end RSTT.Simplicial.Families
