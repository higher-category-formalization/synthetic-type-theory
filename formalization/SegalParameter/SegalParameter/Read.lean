import SegalParameter.Constructors
import Foundation.Semantics.Descent.Assignment

/-!
# Reading the two primitive terms of 5.5 in a language with declarations

Both directions are extracted from the actual section supplied for the
chosen witness. There is no comparison hypothesis for either arrow, the
type of equivalences, or the Segal predicate.
-/
namespace RSTT.Simplicial.Split.Parameter.OpenCore
open Transfer Double Families Ordinary Descent Classifying Transfer.Reedy
open LeanFormalizations.CompleteSegalSpaces
universe u
noncomputable section

variable {decls : List (Arity sig)}
  {D : Coordinates (RSTT.Language.mk theory decls) Split.model.{u}}
  {Γ : Context (RSTT.Language.mk theory decls)}
  {a : Ty sig Γ.n Γ.m} {W E : Double.{u}}

def atStage (g : Double.Hom W (D.obj Γ)) : Stage D Γ.base Γ.m W := ⟨_,Γ.wf,g⟩

def family (t : IsType Γ.base Γ.tel a) (g : Double.Hom W (D.obj Γ)) : TypeOver W :=
  Family.pull (D.ty (Γ := Γ) ⟨a,t⟩) g

/-- The actual coordinate of a term at its own classifier, pulled to the input stage. -/
def read (L : D.Basic) (w : Witness Γ.base Γ.tel a) (g : Double.Hom W (D.obj Γ)) :
    (family (Γ := Γ) (D := D) w.typed.regular.out g).Value :=
  let x : Classifying.Value Γ := ⟨w.term, a, w.typed⟩
  Split.value (Split.model.reindex (⟨D.val x,L.typed x⟩ : Split.model.At (D.ty x.code)) g)

/-- The map of the section retains its original display and term. -/
theorem map_read (L : D.Basic) (w : Witness Γ.base Γ.tel a)
    (g : Double.Hom W (D.obj Γ)) :
    (⟨(family (Γ := Γ) (D := D) w.typed.regular.out g).d,
      (read (Γ := Γ) L w g).map⟩ : Element admissible W) =
    Element.pull (D.val (Γ := Γ) ⟨w.term,a,w.typed⟩) g :=
  let x : Classifying.Value Γ := ⟨w.term,a,w.typed⟩
  let y := Split.model.reindex (⟨D.val x,L.typed x⟩ : Split.model.At (D.ty x.code)) g
  Element.recover y.val y.property

theorem read_natural {V : Double.{u}} (L : D.Basic) (w : Witness Γ.base Γ.tel a)
    (g : Double.Hom W (D.obj Γ)) (j : Double.Hom V W) :
    (read (Γ := Γ) L w g).pull j = read (Γ := Γ) L w (g.comp j) := by
  have e := (congrArg (fun x => Element.pull x j) (map_read (Γ := Γ) L w g)).trans
    (map_read (Γ := Γ) L w (g.comp j)).symm
  exact Sec.ext (eq_of_heq (Element.mk.inj e).2)

/-- The classifier functor obtained from all the equations reads the same section. -/
def through (L : D.Equations) (w : Witness Γ.base Γ.tel a)
    (g : Double.Hom W (D.obj Γ)) :
    (family (Γ := Γ) (D := D) w.typed.regular.out g).Value :=
  let c : Classifying.Code Γ := ⟨a,w.typed.regular.out⟩
  let k := L.laws.functor.classifier (X := Γ) (Quotient.mk _ c)
  Split.value (Split.model.reindex (Classifying.interpret k w.typed) g)

theorem read_through (L : D.Equations) (w : Witness Γ.base Γ.tel a)
    (g : Double.Hom W (D.obj Γ)) :
    through (Γ := Γ) L w g = read (Γ := Γ) L.toBasic w g := by
  let x : Classifying.Value Γ := ⟨w.term, a, w.typed⟩
  let k := L.laws.functor.classifier (X := Γ) (Quotient.mk _ x.code)
  have h : Classifying.interpret k w.typed = (⟨D.val x,L.typed x⟩ : Split.model.At (D.ty x.code)) :=
    Subtype.ext (L.realization x)
  exact congrArg (fun y : Split.model.At (D.ty x.code) => Split.value (Split.model.reindex y g)) h

variable (L : D.Basic) (t : IsType Γ.base Γ.tel a) (g : Double.Hom W (D.obj Γ))

/-- Local laws determine the classifier names at the requested stage.
The input on the left is the actual interpretation of the Segal formula. -/
theorem classifiers (H : Constructors Γ.base L) (beta : Beta Γ.base D) :
    let S := family (Γ := Γ) (D := D) (Segal.segalForm t) g
    let R := test (family (Γ := Γ) (D := D) t g) horn₂₁InSimplex
    family (Γ := Γ) (D := D) (Segal.theorem55 t).1.typed.regular.out g = arrow S R ∧
      family (Γ := Γ) (D := D) (Segal.theorem55 t).2.typed.regular.out g = arrow R S := by
  let e := atStage (Γ := Γ) (D := D) g
  have x : e.ty a (family (Γ := Γ) (D := D) t g) := ⟨t,rfl⟩
  have s : e.ty (Segal.isSegal a) (family (Γ := Γ) (D := D) (Segal.segalForm t) g) :=
    ⟨Segal.segalForm t,rfl⟩
  let K := laws L (Constructors.stable L H) beta
  have r := K.criterion horn₂₁InSimplex (e := e) (a := a) x
  exact ⟨Stage.ty.read L (K.arrow s r) _, Stage.ty.read L (K.arrow r s) _⟩

/-- Return both actual maps. Their endpoint classifiers are consequences of
the five constructor laws and the indicated beta instance. -/
def directions (H : Constructors Γ.base L) (beta : Beta Γ.base D) :
    let S := family (Γ := Γ) (D := D) (Segal.segalForm t) g
    let R := test (family (Γ := Γ) (D := D) t g) horn₂₁InSimplex
    (arrow S R).Value × (arrow R S).Value :=
  let c := classifiers (Γ := Γ) L t g H beta
  (c.1 ▸ read (Γ := Γ) L (Segal.theorem55 t).1 g,
   c.2 ▸ read (Γ := Γ) L (Segal.theorem55 t).2 g)

def act {S R : TypeOver W} (s : (arrow S R).Value) (x : S.Value) : R.Value :=
  Geometry.useArrow (x := S) (y := R) s x

theorem comparison (H : Constructors Γ.base L) (beta : Beta Γ.base D) :
    Nonempty (family (Γ := Γ) (D := D) (Segal.segalForm t) g).Value ↔
      Nonempty (test (family (Γ := Γ) (D := D) t g) horn₂₁InSimplex).Value :=
  let m := directions (Γ := Γ) L t g H beta
  ⟨fun ⟨x⟩ => ⟨act m.1 x⟩, fun ⟨y⟩ => ⟨act m.2 y⟩⟩

theorem open55 (H : Constructors Γ.base L) (beta : Beta Γ.base D) :
    let A := family (Γ := Γ) (D := D) t g
    Nonempty (family (Γ := Γ) (D := D) (Segal.segalForm t) g).Value ↔
      Triv (Fibers.total (Restriction.morphism horn₂₁InSimplex A.d.p A.name)) :=
  (comparison (Γ := Γ) L t g H beta).trans
    (Restriction.open_test _ _ (family (Γ := Γ) (D := D) t g).d.ok)

end
end RSTT.Simplicial.Split.Parameter.OpenCore
