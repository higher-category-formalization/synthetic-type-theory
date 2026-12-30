import FamilyTransfer.Typed.Meaning

/-!
# The restriction term in RS 5.5

Evaluate the lambda term using ordinary application, shape abstraction,
evaluation and the variable rule. Identify its action in every context
and compare the induced map with the one in (A.22).
-/
namespace RSTT.Simplicial.Families
open Ordinary Transfer Transfer.Double

universe u w
variable {n m : Nat} {B : Base theory.bare n} {G : Profile m}
  {a b : Kind} {I : Cube sig} {D F : Shape I} {t : Tm sig n m}
  {X : Double.{u}} {W : Double.{w}}

noncomputable section
namespace Code

def applyTo (d : Code B G t (.arr a b)) (e : Env X W B G) (y : Hom W (a.obj X)) :
    Hom W (b.obj X) :=
  (uncurry (d.run e)).comp (pair (.id _) y)

theorem apply_lam {r : Tm sig n (m+1)} (d : Code B (more G a) r b)
    (e : Env X W B G) (y : Hom W (a.obj X)) :
    (Code.lam d).applyTo e y = d.run (e.snoc a y) := by
  change ((uncurry (curry ((d.interpret X).comp (extend X B G a)))).comp (pair e.pack y)) = _
  rw [uncurry_curry]
  apply Hom.ext
  intro i j z
  exact congrArg (d.interpret X).app (Prod.ext rfl
    (funext fun k => by cases k using Fin.cases <;> rfl))

def restriction (G : Profile m) (a : Kind) (w : WF B.cube B.faces)
    (j : Shape.Inclusion theory F D) :
    Code B G (.restriction F) (.arr (.diag D a) (.diag F a)) :=
  .lam (.abs (.eval (.var 0) (.var 0)
    (includeMember j (.var 0) (genericMember (B := B) w F))))

/-- No assumption that the incoming section descends to a global diagram. -/
theorem applies (e : Env X W B G) (j : Shape.Inclusion theory F D) (w : WF B.cube B.faces)
    (a : Kind) (y : Hom W (Double.power (geo D) (a.obj X))) :
    (restriction G a w j).applyTo e y = (restrict (embed j) (a.obj X)).comp y := by
  erw [restriction,apply_lam,openAbs]
  change curry ((uncurry y).comp (tensor (.id _) (embed j))) = _
  rw [curry_restrict,curry_uncurry]

/-- The same equation in the split interpretation with explicit empty boundary. -/
theorem asSection (e : Env X W B G) (j : Shape.Inclusion theory F D) (w : WF B.cube B.faces)
    (a : Kind) (y : Diagrams.Diagram W D (a.obj X)) :
    Diagrams.diagram (D := F) (X := a.obj X) ((restriction G a w j).applyTo e y.map) =
      Diagrams.smaller j y :=
  Sec.ext ((applies e j w a y.map).trans (Diagrams.smaller_map j y).symm)

end Code

abbrev start : Base theory.bare 0 := ⟨CubeCtx.empty,[]⟩
abbrev nil : Profile 0 := Fin.elim0

def empty (X : Double.{u}) (W : Double.{w}) : Env X W start nil where
  pt := {
    app := fun _ => ⟨Fin.elim0,fun i => Fin.elim0 i,fun _ h => nomatch h⟩
    nat := fun _ _ _ => Subtype.ext (funext fun i => Fin.elim0 i) }
  tm i := Fin.elim0 i

/-- The input coordinate ranges over the whole exponential. -/
def action {t : Tm sig 0 0} (d : Code start nil t (.arr a b)) (X : Double.{u}) :
    Hom (a.obj X) (b.obj X) :=
  d.applyTo (empty X (a.obj X)) (.id _)

def hornCode : Code start nil (.restriction horn₂₁)
    (.arr (.diag (simplex 2) .atom) (.diag horn₂₁ .atom)) :=
  Code.restriction nil .atom .nil horn₂₁InSimplex

/-- Checking the same term under any already-formed carrier. -/
def hornTyped {A : Ty sig 0 0} (h : IsType start .nil A) :
    HasType start .nil (.restriction horn₂₁)
      ((Ty.diagram (simplex 2) A).arrow (.diagram horn₂₁ A)) :=
  hornCode.typed h (fun j => Fin.elim0 j)

def interpreted (X : Double.{u}) :
    Hom (Double.power (geo (simplex 2)) X) (Double.power (geo horn₂₁) X) :=
  action hornCode X

theorem interpreted_eq (X : Double.{u}) : interpreted X = rs55 X :=
  Code.applies (empty X _) horn₂₁InSimplex .nil .atom (.id _)

def compare (X : Double.{u}) : Comparison (interpreted X) (a22 X) :=
  (interpreted_eq X).symm ▸ compare55 X

theorem test (X : Double.{u}) : RectangleTest (interpreted X) ↔ RectangleTest (a22 X) :=
  (compare X).test

end
end RSTT.Simplicial.Families
