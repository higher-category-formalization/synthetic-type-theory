import SimplicialSound.Retract

/-!
# Reindexing dependent extension data by a pasted program

The 5.21 derivations use a constant carrier over the shapes. At the
semantic level the evaluator acts more generally on sections of a
display varying over the parameters and the shape. Both components of
the boundary square matter for the return trip.
-/
namespace RSTT.Simplicial.Families.Sound
open Ordinary Transfer Transfer.Double Segal Segal.Split

universe u v w r
variable {n m i j : Nat} {B : Base theory n} {Γ : Ctx sig n m}
  {I J : Cube sig} {K : Shape I} {L : Shape J}
  {A : Ty sig n m} {h f : Tm sig n m} {t : Tm sig (n+1) m}
  {p q : Point sig n} {k : Split.Side}
  {W : Double.{w}} {V : Double.{v}} {X : Double.{u}} {Y : Double.{r}}

namespace Program
open Extension
variable {C : Shape I} {F : Shape J}
  {src : Shape.Inclusion theory F L} {dst : Shape.Inclusion theory C K}
  {r : Hom X Y} {a : Hom (prod W (geo L)) Y}
  {b : Sec r (a.comp (Families.base W (embed src)))}
  (c : Program src dst f)

/-- Pull the prescribed boundary along the rim action, over the family
pulled back by the full action. -/
def onBoundary (b : Sec r (a.comp (Families.base W (embed src)))) :
    Sec r ((a.comp (Families.base W (Plan.map c.full))).comp
      (Families.base W (embed dst))) :=
  ⟨b.map.comp (Families.base W (Plan.map c.rim)),by
    refine (congrArg (fun m => Hom.comp m (Families.base W (Plan.map c.rim))) b.lies).trans ?_
    exact Hom.ext fun z => congrArg a.app
      (Prod.ext rfl (Hom.at (Plan.square c.full c.rim dst src).symm z.2))⟩

def dependent (v : Term b) : Term (i := embed dst)
    (a := a.comp (Families.base W (Plan.map c.full))) (c.onBoundary b) :=
  ⟨pre c.full v.map, (classify _).mpr (by
    obtain ⟨l,h⟩ := (classify _).mp v.lies
    rw [pre_map]
    refine ⟨congrArg (fun m => Hom.comp m (Families.base W (Plan.map c.full))) l, ?_⟩
    refine Eq.trans ?_ (congrArg (fun m => Hom.comp m (Families.base W (Plan.map c.rim))) h)
    change ((uncurry v.map).comp (Families.base W (Plan.map c.full))).comp (Families.base W (embed dst)) = _
    exact Hom.ext fun z => congrArg (uncurry v.map).app
      (Prod.ext rfl (Hom.at (Plan.square c.full c.rim dst src) z.2)))⟩

theorem dependent_beta (v : Term b) (z : Hom W (geo K)) :
    Extension.eval (c.dependent v) z = Extension.eval v ((Plan.map c.full).comp z) := by
  apply Sec.ext
  change (uncurry (pre c.full v.map)).comp _ = _
  rw [pre_map]
  rfl

theorem dependent_natural (v : Term b) (e : Hom V W) :
    c.dependent (a := a.comp (over e _)) (b := b.pull (over e _)) (reindex v e) =
      reindex (c.dependent v) e :=
  Sec.ext (pre_natural c.full v.map e)

theorem dependent_pointOn {U : Shape I} (j : Shape.Inclusion theory K U)
    (v : Term b) (z z' : Hom W (geo K)) (h : (embed j).comp z = (embed j).comp z') :
    HEq (Extension.eval (c.dependent v) z) (Extension.eval (c.dependent v) z') :=
  (pointOn j h (openBody (c.dependent v)).sectionOn).2

end Program

namespace Dependent
open Extension
variable {r : Hom X Y} {a : Hom (prod W (geo (simplex 3))) Y}
  {b : Sec r (a.comp (Families.base W (embed (spine k))))}

/-- Apply the 5.21 forward program to a section whose type can vary over
the tetrahedron. -/
def lift (v : Term b) := (forward (n := 0) (m := 0) k).dependent v

theorem name_return (k : Split.Side) (a : Hom (prod W (geo (simplex 3))) Y) :
    (a.comp (Families.base W (cut k))).comp (Families.base W (diagonal k)) = a :=
  Hom.ext fun z => congrArg a.app (Prod.ext rfl (Hom.at (cut_diagonal k) z.2))

theorem rim_return (k : Split.Side) (b : Hom (prod W (geo k.rim)) X) :
    (b.comp (Families.base W (rimCut k))).comp (Families.base W (rimDiagonal k)) = b :=
  Hom.ext fun z => congrArg b.app (Prod.ext rfl (Hom.at (cut_rim_diagonal k) z.2))

/-- Convert both constraints of the dependent term along the two return
equations. The underlying section is evaluation of the reverse program. -/
def lower (v : Term (i := embed k.inc)
    (a := a.comp (Families.base W (cut k))) ((forward (n := 0) (m := 0) k).onBoundary b)) :
    Term b :=
  let y := (reverse (n := 0) (m := 0) k).dependent
    (a := a.comp (Families.base W (cut k))) (b := (forward (n := 0) (m := 0) k).onBoundary b) v
  let h := (classify _).mp y.lies
  ⟨y.map, (classify _).mpr ⟨h.1.trans (name_return k a), h.2.trans (rim_return k b.map)⟩⟩

theorem retract (v : Term b) : lower (k := k) (a := a) (b := b) (lift v) = v := by
  apply Sec.ext
  change pre (backPlan k) (pre (fullPlan k) v.map) = _
  rw [pre_map,pre_map]
  exact uncurry_inj (name_return k (uncurry v.map))

end Dependent

end RSTT.Simplicial.Families.Sound
