import ReedyModel.Parameter.Coordinates

/-!
# The two classifiers in 5.5 from preservation of operations

The interpretation of the term in the fiber is obtained by a β step
and horizontal currying. No comparison for a specific implication, an
equivalence or an internal contractibility predicate is a hypothesis.
-/
namespace RSTT.Simplicial.Split.Parameter.Core
open Transfer Double Families Ordinary Descent Classifying Transfer.Reedy
open LeanFormalizations.CompleteSegalSpaces
universe u
noncomputable section

variable {n m : Nat} {W E : Double.{u}} {B : Base theory.bare n}
  {D : Coordinates theory.bare Split.model.{u}}

def stages {I : Cube sig} {J F : Shape I} (i : Shape.Inclusion theory J F)
    {Γ : Ctx sig n m} {a : Ty sig n m} (t : IsType B Γ a) :
    CompositeExtension B Γ (.empty I) J F (a.ps .weaken) .abort :=
  let d := (Diagram.form F t).openExt
  ⟨.ofEmpty _,i,d.ctx,d.family,d.boundary⟩

def body {I : Cube sig} {J F : Shape I} (i : Shape.Inclusion theory J F)
    {Γ : Ctx sig n m} {a : Ty sig n m} (t : IsType B Γ a) :
    HasType B (Γ.snoc (.diagram F a)) (.extLam J (Tm.var 0).openSection)
      ((Ty.diagram J a).sub TSub.shift) :=
  let c := stages i t
  (c.weaken c.left.extend).forwardFirst c.left.newest

/-- The equations concern the interpretation of constructors.
The last clause describes abstraction of the open generic section
over a smaller shape. It uses the actual map of its domain. -/
structure Operations (B : Base theory.bare n) (L : D.Basic) : Prop where
  pi : ∀ {m W} {e : Stage D B m W} {a b A C} (d : e.ty a A),
    (Stage.extend L d).ty b C → e.ty (.pi a b) (TypeOver.pi A C)
  sigma : ∀ {m W} {e : Stage D B m W} {a b A C} (d : e.ty a A),
    (Stage.extend L d).ty b C → e.ty (.sigma a b) (TypeOver.sigma A C)
  path : ∀ {m W} {e : Stage D B m W} {a A s t x y}, e.ty a A →
    e.tm a s A x → e.tm a t A y → e.ty (.path a s t) (TypeOver.identity A x y)
  diagram : ∀ {m W} {e : Stage D B m W} {a A} {I : Cube sig} (F : Shape I),
    e.ty a A → e.ty (.diagram F a) (diagrams A F)
  abstractOpen : ∀ {m W} {e : Stage D B m W} {a A} {I : Cube sig} {J F : Shape I}
    (i : Shape.Inclusion theory J F) (d : e.ty a A)
    (f : e.ty (.diagram F a) (diagrams A F)),
    let z := Stage.extend L f
    Element.pull (D.val (Coordinates.sectionAt z.wf (body i d.choose))) z.atPoint =
      ⟨(diagrams A J).d,curry ((uncurry (fresh (diagrams A F)).map).comp
        (tensor (.id _) (horizontal (inclusion i))))⟩

variable (L : D.Equations) (H : Operations B L.toBasic)

include H in
theorem laws : (profile B L.toBasic).Laws where
  weaken := Stage.weaken L.toBasic
  newest := Stage.newest L.toBasic
  older d t := Stage.older L.toBasic d t
  pi := H.pi
  sigma := H.sigma
  path := H.path
  diagrams := H.diagram
  applyRestriction := by
    intro m W e a A I J F i d f
    let z := Stage.extend L.toBasic f
    let b := body i d.choose
    let h := b.expandLam
    refine ⟨h.regular.out.2.1,?_⟩
    have eq := L.terms h z.wf h.regular.out.2.1 b
    refine (congrArg (fun t => Element.pull t z.atPoint) eq).trans ?_
    refine (H.abstractOpen i d f).trans ?_
    exact congrArg (Element.mk (diagrams A J).d)
      (congrArg (Double.Hom.comp (Double.restrict (horizontal (inclusion i)) A.d.E))
        (curry_uncurry (Restriction.value F A.d.p A.name)))

variable {Γ : Context theory.bare} {a : Ty sig Γ.n Γ.m}

def atStage (g : Double.Hom W (D.obj Γ)) : Stage D Γ.base Γ.m W := ⟨_,Γ.wf,g⟩

def family (t : IsType Γ.base Γ.tel a) (g : Double.Hom W (D.obj Γ)) : TypeOver W :=
  Family.pull (D.ty (Γ := Γ) ⟨a,t⟩) g

include L in
theorem matchArrow {b c : Ty sig Γ.n Γ.m} {A C : TypeOver W}
    (w : Witness Γ.base Γ.tel (b.arrow c)) (g : Double.Hom W (D.obj Γ))
    (d : (atStage (Γ := Γ) (D := D) g).ty (b.arrow c) (arrow A C)) :
    Geometry.Matches (Γ := Γ) D w g A C :=
  ⟨function_fib A.d.ok C.d.ok,d.read L.toBasic w.typed.regular.out⟩

variable (t : IsType Γ.base Γ.tel a) (g : Double.Hom W (D.obj Γ))

theorem classifiers (H : Operations Γ.base L.toBasic) :
    let S := family (Γ := Γ) (D := D) (Segal.segalForm t) g
    let R := test (family (Γ := Γ) (D := D) t g) horn₂₁InSimplex
    Geometry.Matches (Γ := Γ) D (Segal.theorem55 t).1 g S R ∧
      Geometry.Matches (Γ := Γ) D (Segal.theorem55 t).2 g R S := by
  let e := atStage (Γ := Γ) (D := D) g
  have x : e.ty a (family (Γ := Γ) (D := D) t g) := ⟨t,rfl⟩
  have s : e.ty (Segal.isSegal a) (family (Γ := Γ) (D := D) (Segal.segalForm t) g) :=
    ⟨Segal.segalForm t,rfl⟩
  let K := laws L H
  have r := K.criterion horn₂₁InSimplex (e := e) (a := a) x
  exact ⟨matchArrow (Γ := Γ) L _ g (K.arrow s r),matchArrow (Γ := Γ) L _ g (K.arrow r s)⟩

theorem open55 (H : Operations Γ.base L.toBasic) :
    let A := family (Γ := Γ) (D := D) t g
    Nonempty (family (Γ := Γ) (D := D) (Segal.segalForm t) g).Value ↔
      Triv (Fibers.total (Restriction.morphism horn₂₁InSimplex A.d.p A.name)) :=
  let h := classifiers (Γ := Γ) L t g H
  Geometry.open55 (Γ := Γ) t L g _ _ (family (Γ := Γ) (D := D) t g).d.ok h.1 h.2

theorem segal55 (g : Double.Hom terminal (D.obj Γ)) (H : Operations Γ.base L.toBasic)
    (h : IsReedyFibrant (obj E))
    (ha : family (Γ := Γ) (D := D) t g = constant h) :
    Nonempty (family (Γ := Γ) (D := D) (Segal.segalForm t) g).Value ↔ IsSegalSpace (obj E) := by
  obtain ⟨f,r⟩ := classifiers (Γ := Γ) L t g H
  rw [ha] at f r
  exact Geometry.segal55 (Γ := Γ) t L g _ h f r

end
end RSTT.Simplicial.Split.Parameter.Core
