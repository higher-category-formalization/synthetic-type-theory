import SegalParameter.Stages

/-!
# The two classifiers in 5.5 from preservation of operations

The interpretation of the term in the fiber is obtained by a β step
and horizontal currying. No comparison for a specific implication, an
equivalence or an internal contractibility predicate is a hypothesis.
-/
namespace RSTT.Simplicial.Split.Parameter.OpenCore
open Transfer Double Families Ordinary Descent Classifying Transfer.Reedy

universe u
noncomputable section

variable {decls : List (Arity sig)}
variable {n m : Nat} {W E : Double.{u}} {B : Base (RSTT.Language.mk theory decls) n}
  {D : Coordinates (RSTT.Language.mk theory decls) Split.model.{u}}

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
structure Operations (B : Base (RSTT.Language.mk theory decls) n) (L : D.Basic) : Prop where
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

/-- The single beta comparison used by the profile. It compares restriction
of a generic diagram with its body, prior to any reindexing of the display. -/
def Beta (B : Base (RSTT.Language.mk theory decls) n)
    (D : Coordinates (RSTT.Language.mk theory decls) Split.model.{u}) : Prop :=
  ∀ {m} {Γ : Ctx sig n m} {a : Ty sig n m} {I : Cube sig} {J F : Shape I}
    (w : WFContext B (Γ.snoc (.diagram F a))) (i : Shape.Inclusion theory J F)
    (t : IsType B Γ a),
    D.val (Coordinates.sectionAt w (body i t).expandLam.regular.out.2.1) =
    D.val (Coordinates.sectionAt w (body i t))

theorem beta_of_equations (L : D.Equations) : Beta B D :=
  fun w i t => L.terms (body i t).expandLam w _ (body i t)

variable (L : D.Basic) (H : Operations B L) (beta : Beta B D)

include H beta in
theorem laws : (profile B L).Laws where
  weaken := Stage.weaken L
  newest := Stage.newest L
  older d t := Stage.older L d t
  pi := H.pi
  sigma := H.sigma
  path := H.path
  diagrams := H.diagram
  applyRestriction := by
    intro m W e a A I J F i d f
    let z := Stage.extend L f
    let b := body i d.choose
    let h := b.expandLam
    refine ⟨h.regular.out.2.1,?_⟩
    have eq := beta z.wf i d.choose
    refine (congrArg (fun t => Element.pull t z.atPoint) eq).trans ?_
    refine (H.abstractOpen i d f).trans ?_
    exact congrArg (Element.mk (diagrams A J).d)
      (congrArg (Double.Hom.comp (Double.restrict (horizontal (inclusion i)) A.d.E))
        (curry_uncurry (Restriction.value F A.d.p A.name)))

end
end RSTT.Simplicial.Split.Parameter.OpenCore

/-!
# Reducing all stages to the generic stage

The canonical map into the interpreted context extension is the pairing
with the newest variable. Its pullback along any stage has the same
coordinates as the map used by Stage.extend. Uniqueness gives the two
binder equations simultaneously.
-/
namespace RSTT.Simplicial.Split.Parameter.OpenCore
open Transfer Double Families Ordinary Descent Classifying
open Coordinates (family sectionAt)
universe u
noncomputable section
variable {decls : List (Arity sig)}
variable {D : Coordinates (RSTT.Language.mk theory decls) Split.model.{u}} (L : D.Basic)
  {Γ : Context (RSTT.Language.mk theory decls)} (a : Code Γ)

namespace Canonical

def generic : Double.Hom (Family.total (D.ty a)) (D.obj a.snoc) :=
  (L.pair a (Family.projection (D.ty a)) (Family.newest (D.ty a)) (Split.model.tp_q _)).choose

theorem proj :
    Double.Hom.comp (D.proj a) (generic L a) = Family.projection (D.ty a) :=
  (L.pair a _ _ (Split.model.tp_q _)).choose_spec.1

theorem last :
    Element.pull (D.val a.last) (generic L a) = Family.newest (D.ty a) :=
  (L.pair a _ _ (Split.model.tp_q _)).choose_spec.2.1

def bodyType (V : TypeOver (D.obj a.snoc)) := V.pull (generic L a)

variable {W : Double.{u}} (g : Double.Hom W (D.obj Γ))

theorem cartesian (f : Double.Hom (Family.pull (D.ty a) g).total (D.obj a.snoc))
    (p : Double.Hom.comp (D.proj a) f = g.comp (Family.pull (D.ty a) g).projection)
    (q : Element.pull (D.val a.last) f = (Family.pull (D.ty a) g).newest) :
    f = (generic L a).comp (lift (Family.d (D.ty a)).p (Family.name (D.ty a)) g) := by
  let A := Family.pull (D.ty a) g
  let k := lift (Family.d (D.ty a)).p (Family.name (D.ty a)) g
  obtain ⟨v,_,_,unique⟩ := L.pair a (g.comp A.projection) A.newest (Split.model.tp_q A)
  have u := unique f p q
  exact u.trans (unique ((generic L a).comp k)
    (congrArg (fun h => Double.Hom.comp h k) (proj L a))
    (congrArg (fun x => Element.pull x k) (last L a))).symm

theorem bind (A : TypeOver W)
    (s : Family.pull (D.ty a) g = A)
    (f : Double.Hom A.total (D.obj a.snoc))
    (p : Double.Hom.comp (D.proj a) f = g.comp A.projection)
    (q : Element.pull (D.val a.last) f = A.newest)
    (V : TypeOver (D.obj a.snoc)) :
    (TypeOver.pi (D.ty a) (bodyType L a V)).pull g = TypeOver.pi A (V.pull f) ∧
    (TypeOver.sigma (D.ty a) (bodyType L a V)).pull g = TypeOver.sigma A (V.pull f) := by
  subst A
  rw [cartesian L a g f p q]
  exact ⟨(TypeOver.pi_pull _ _ _).symm,(TypeOver.sigma_pull _ _ _).symm⟩

variable {n m : Nat} {B : Base (RSTT.Language.mk theory decls) n} {Δ : Ctx sig n m} {r : Ty sig n m}
  {x y : Tm sig n m} (w : WFContext B Δ) (d : IsType B Δ r)

def observation (k : HasType B Δ x r) :
    Family.Value (D.ty (Coordinates.family w d)) :=
  Element.asValue (D.val (sectionAt w k))
    ((L.typed _).trans (L.tyRaw (B := Coordinates.family w d) rfl))

theorem observes (k : HasType B Δ x r) :
    (⟨Family.d (D.ty (Coordinates.family w d)), (observation L w d k).map⟩ :
      Element admissible (D.obj (Coordinates.fiber w))) = D.val (sectionAt w k) :=
  Element.recover _ _

theorem path (g : Double.Hom W (D.obj (Coordinates.fiber w)))
    (A : TypeOver W) (s : Family.pull (D.ty (Coordinates.family w d)) g = A)
    (k : HasType B Δ x r) (j : HasType B Δ y r) (a b : A.Value)
    (u : Element.pull (D.val (sectionAt w k)) g = ⟨A.d,a.map⟩)
    (v : Element.pull (D.val (sectionAt w j)) g = ⟨A.d,b.map⟩) :
    (TypeOver.identity (D.ty (Coordinates.family w d)) (observation L w d k)
      (observation L w d j)).pull g = TypeOver.identity A a b := by
  subst A
  rw [← observes L w d k] at u
  rw [← observes L w d j] at v
  have h : (observation L w d k).pull g = a := Sec.ext (eq_of_heq (Element.mk.inj u).2)
  have h' : (observation L w d j).pull g = b := Sec.ext (eq_of_heq (Element.mk.inj v).2)
  subst a b
  rfl

variable {J : Cube sig} {K F : Shape J}

def openMap {Y V : Double.{u}} (i : Shape.Inclusion theory K F)
    (s : Double.Hom Y (Double.power (horiz (shape F)) V)) :=
  curry ((uncurry s).comp (tensor (.id _) (horizontal (inclusion i))))

theorem open_pre {Y V Z : Double.{u}} (i : Shape.Inclusion theory K F)
    (s : Double.Hom Y (Double.power (horiz (shape F)) V))
    (f : Double.Hom Z Y) : (openMap i s).comp f = openMap i (s.comp f) := by
  unfold openMap
  rw [curry_restrict,curry_restrict,curry_uncurry,curry_uncurry]
  rfl

theorem sameBody {X Y Z : Double.{u}} (i : Shape.Inclusion theory K F)
    {T : TypeOver X} {A : TypeOver W} (j : Double.Hom W X) (h : T.pull j = A)
    {s : Double.Hom Y (Double.power (horiz (shape F)) T.d.E)}
    {t : Double.Hom Z (Double.power (horiz (shape F)) A.d.E)}
    (f : Double.Hom Z Y)
    (q : Element.pull ⟨(diagrams T F).d,s⟩ f = ⟨(diagrams A F).d,t⟩) :
    Element.pull ⟨(diagrams T K).d,openMap i s⟩ f = ⟨(diagrams A K).d,openMap i t⟩ := by
  subst A
  have e : s.comp f = t := eq_of_heq (Element.mk.inj q).2
  subst t
  exact congrArg (Element.mk (diagrams T K).d) (open_pre i s f)

end Canonical

/-- Each operation is checked once, at its own syntactic context. -/
structure Constructors {n : Nat} (B : Base (RSTT.Language.mk theory decls) n) (L : D.Basic) : Prop where
  pi : ∀ {m} {Δ : Ctx sig n m} (w : WFContext B Δ) {a b} (d : IsType B Δ a)
    (c : IsType B (Δ.snoc a) b),
    D.ty (Coordinates.family w (.piF d c)) =
      TypeOver.pi (D.ty (Coordinates.family w d))
        (Canonical.bodyType L (Coordinates.family w d)
          (D.ty (Coordinates.family (.snoc w d) c)))
  sigma : ∀ {m} {Δ : Ctx sig n m} (w : WFContext B Δ) {a b} (d : IsType B Δ a)
    (c : IsType B (Δ.snoc a) b),
    D.ty (Coordinates.family w (.sigmaF d c)) =
      TypeOver.sigma (D.ty (Coordinates.family w d))
        (Canonical.bodyType L (Coordinates.family w d)
          (D.ty (Coordinates.family (.snoc w d) c)))
  path : ∀ {m} {Δ : Ctx sig n m} (w : WFContext B Δ) {a x y} (d : IsType B Δ a)
    (s : HasType B Δ x a) (t : HasType B Δ y a),
    D.ty (Coordinates.family w (.pathF d s t)) =
      TypeOver.identity (D.ty (Coordinates.family w d))
        (Canonical.observation L w d s) (Canonical.observation L w d t)
  diagram : ∀ {m} {Δ : Ctx sig n m} (w : WFContext B Δ) {a} (d : IsType B Δ a)
    {I : Cube sig} (F : Shape I),
    D.ty (Coordinates.family w (Diagram.form F d)) = diagrams (D.ty (Coordinates.family w d)) F
  abstractOpen : ∀ {m} {Δ : Ctx sig n m} (w : WFContext B Δ) {a} (d : IsType B Δ a)
    {I : Cube sig} {J F : Shape I} (i : Shape.Inclusion theory J F)
    (f : IsType B Δ (.diagram F a)),
    let A := D.ty (Coordinates.family w d)
    let V := Coordinates.family w f
    ∃ s : Double.Hom (D.obj V.snoc) (Double.power (horiz (shape F)) (Family.d A).E),
      D.val V.last = (⟨(diagrams A F).d,s⟩ : Element admissible _) ∧
      D.val (sectionAt (.snoc w f) (body i d)) =
        (⟨(diagrams A J).d,Canonical.openMap i s⟩ : Element admissible _)

variable {n : Nat} {B : Base (RSTT.Language.mk theory decls) n}

theorem Constructors.stable (H : Constructors B L) : Operations B L where
  pi := by
    intro m W e a b A C d k
    obtain ⟨c,rfl⟩ := k
    refine ⟨.piF d.choose c,?_⟩
    obtain ⟨p,q⟩ := (Stage.pair L d).choose_spec
    exact (congrArg (fun V => Family.pull V e.atPoint) (H.pi e.wf d.choose c)).trans
      (Canonical.bind L _ _ _ d.choose_spec _ p q (D.ty (Coordinates.family _ c))).1
  sigma := by
    intro m W e a b A C d k
    obtain ⟨c,rfl⟩ := k
    refine ⟨.sigmaF d.choose c,?_⟩
    obtain ⟨p,q⟩ := (Stage.pair L d).choose_spec
    exact (congrArg (fun V => Family.pull V e.atPoint) (H.sigma e.wf d.choose c)).trans
      (Canonical.bind L _ _ _ d.choose_spec _ p q (D.ty (Coordinates.family _ c))).2
  path := by
    intro m W e a A s t x y d u v
    obtain ⟨j,h⟩ := u
    obtain ⟨k,r⟩ := v
    refine ⟨.pathF d.choose j k,?_⟩
    exact (congrArg (fun V => Family.pull V e.atPoint) (H.path e.wf d.choose j k)).trans
      (Canonical.path L _ _ _ _ d.choose_spec _ _ _ _ h r)
  diagram := by
    intro m W e a A I F d
    obtain ⟨t,rfl⟩ := d
    exact ⟨Diagram.form F t,
      (congrArg (fun V => Family.pull V e.atPoint) (H.diagram e.wf t F)).trans
        (diagram_pull _ _ _).symm⟩
  abstractOpen := by
    intro m W e a A I J F i d f
    obtain ⟨s,v,b⟩ := H.abstractOpen e.wf d.choose i f.choose
    let g := (Stage.extend L f).atPoint
    have k := (congrArg (fun x => Element.pull x g) v.symm).trans (Stage.pair L f).choose_spec.2
    exact (congrArg (fun x => Element.pull x g) b).trans
      (Canonical.sameBody i e.atPoint d.choose_spec (s := s)
        (t := (fresh (diagrams A F)).map) g k)

end
end RSTT.Simplicial.Split.Parameter.OpenCore
