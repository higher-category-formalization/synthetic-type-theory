import ReedyModel.Evaluation.Compute
import ReedyModel.Evaluation.Classifier

/-!
# Reading the two terms without a functor on equality classes

The constructor comparison only uses ordinary β at the generic
variable of the domain of the restriction map. Reading a particular
term uses typing. Factoring the reader through judgmental equality
requires further equations.
-/
namespace RSTT.Simplicial.Split.Geometry.Graph
open Ordinary Descent Classifying Transfer Transfer.Double Families Parameter Parameter.Core
open Transfer.Reedy
open LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
variable {R : Evaluation.{u}} (h : Graph R) {Γ : Context theory.bare}
  {W E : Double.{u}} {a : Ty sig Γ.n Γ.m}

theorem laws {n} {B : Base theory.bare n} (K : Operations B h.basic) (k : Reduces R) :
    (profile B h.basic).Laws where
  weaken := Stage.weaken h.basic
  newest := Stage.newest h.basic
  older d t := Stage.older h.basic d t
  pi := K.pi
  sigma := K.sigma
  path := K.path
  diagrams := K.diagram
  applyRestriction := by
    intro m W e a A I J F i d f
    let z := Stage.extend h.basic f
    let b := body i d.choose
    let u := b.expandLam
    refine ⟨u.regular.out.2.1,?_⟩
    have eq := h.reopen k z.wf u.regular.out.2.1 b
    refine (congrArg (fun t => Element.pull t z.atPoint) eq).trans ?_
    refine (K.abstractOpen i d f).trans ?_
    exact congrArg (Element.mk (diagrams A J).d)
      (congrArg (Double.Hom.comp (Double.restrict (horizontal (inclusion i)) A.d.E))
        (curry_uncurry (Restriction.value F A.d.p A.name)))


theorem matchBoth (k : Reduces R) (r : Restricts R)
    (t : IsType Γ.base Γ.tel a) (g : Double.Hom W (h.reader.coords.obj Γ)) :
    let S := Core.family (Γ := Γ) (D := h.reader.coords) (Segal.segalForm t) g
    let V := test (Core.family (Γ := Γ) (D := h.reader.coords) t g) horn₂₁InSimplex
    Matches (Γ := Γ) h.reader.coords (Segal.theorem55 t).1 g S V ∧
      Matches (Γ := Γ) h.reader.coords (Segal.theorem55 t).2 g V S := by
  let e := atStage (Γ := Γ) (D := h.reader.coords) g
  have x : e.ty a (Core.family (Γ := Γ) (D := h.reader.coords) t g) := ⟨t,rfl⟩
  have s : e.ty (Segal.isSegal a)
      (Core.family (Γ := Γ) (D := h.reader.coords) (Segal.segalForm t) g) :=
    ⟨Segal.segalForm t,rfl⟩
  let K := h.laws (B := Γ.base) (Constructors.stable h.basic (h.constructors r)) k
  have v := K.criterion horn₂₁InSimplex (e := e) (a := a) x
  have check {b c : Ty sig Γ.n Γ.m} {A C : TypeOver W}
      (w : Witness Γ.base Γ.tel (b.arrow c)) (d : e.ty (b.arrow c) (Parameter.arrow A C)) :
      Matches (Γ := Γ) h.reader.coords w g A C :=
    ⟨function_fib A.d.ok C.d.ok,d.read h.basic w.typed.regular.out⟩
  exact ⟨check _ (K.arrow s v),check _ (K.arrow v s)⟩

def read (w : Witness Γ.base Γ.tel a) (g : Double.Hom W (h.reader.coords.obj Γ)) :
    (Core.family (Γ := Γ) (D := h.reader.coords) w.typed.regular.out g).Value :=
  (Canonical.observation h.basic Γ.wf w.typed.regular.out w.typed).pull g

theorem use (w : Witness Γ.base Γ.tel a) (g : Double.Hom W (h.reader.coords.obj Γ))
    {A C : TypeOver W} (d : Matches (Γ := Γ) h.reader.coords w g A C) :
    Nonempty A.Value → Nonempty C.Value := by
  rintro ⟨x⟩
  obtain ⟨_,p⟩ := d
  have v := h.read (Γ := Γ) w g
  unfold Core.family at v
  rw [p] at v
  exact ⟨useArrow (x := A) (y := C) v x⟩

theorem segal (k : Reduces R) (r : Restricts R) (t : IsType Γ.base Γ.tel a)
    (g : Double.Hom terminal (h.reader.coords.obj Γ))
    (d : IsReedyFibrant (obj E))
    (p : Core.family (Γ := Γ) (D := h.reader.coords) t g = constant d) :
    Nonempty (Core.family (Γ := Γ) (D := h.reader.coords) (Segal.segalForm t) g).Value ↔
      IsSegalSpace (obj E) := by
  obtain ⟨u,v⟩ := h.matchBoth (Γ := Γ) k r t g
  rw [p] at u v
  exact Iff.trans ⟨h.use (Γ := Γ) _ _ u,h.use (Γ := Γ) _ _ v⟩ (Restriction.transfer55 d)

end
end RSTT.Simplicial.Split.Geometry.Graph
