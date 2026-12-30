import Diagrams.Split.Fibers
import Diagrams.Extension

/-! Empty-boundary shape products and the restriction in RS 5.5. -/
namespace RSTT.Simplicial.Split.Restriction
open Transfer Double Families Families.Extension
universe u
variable {B E X W : Double.{u}} {I : Cube sig} {D F : Shape I}
abbrev empty (D : Shape I) := horizontal (inclusion (Shape.Inclusion.ofEmpty (T := theory) D))

variable {p : Hom E B} (D : Shape I) (a : Hom X B)

abbrev maps (p : Hom E B) := display (empty D) p
def noneOn : Sec p ((a.comp (fst X (horiz (shape D)))).comp (base X (empty D))) :=
  ⟨⟨fun z => False.elim z.2.property.2,fun _ _ z => False.elim z.2.property.2⟩,
    Hom.ext fun z => False.elim z.2.property.2⟩

abbrev code (p : Hom E B) (a : Hom X B) := name (noneOn (p := p) D a)
abbrev space (p : Hom E B) (a : Hom X B) := Sec.context (maps D p) (code D p a)
abbrev down (p : Hom E B) (a : Hom X B) := Sec.drop (maps D p) (code D p a)
abbrev value (p : Hom E B) (a : Hom X B) := (Sec.var (maps D p) (code D p a)).map

theorem code_pull (p : Hom E B) (a : Hom X B) (g : Hom W X) :
    code D p (a.comp g) = (code D p a).comp g := by
  refine Eq.trans ?_ (Extension.name_pull (noneOn D a) g)
  exact congrArg (name (i := empty D) (a := (a.comp g).comp (fst _ _)))
    (Sec.ext (Hom.ext fun z => False.elim z.2.property.2))

variable {D} (i : Shape.Inclusion theory D F)

def morphism (p : Hom E B) (a : Hom X B) :
    Sec (maps D p) ((code D p a).comp (down F p a)) := by
  refine ⟨(restrict (horizontal (inclusion i)) E).comp (value F p a),?_⟩
  rw [← code_pull]
  apply (classify _).mpr
  refine ⟨?_,Hom.ext fun z => False.elim z.2.property.2⟩
  have h := (Sec.var (maps F p) (code F p a)).lies
  have he := h.trans (code_pull F p a (down F p a)).symm
  exact congrArg (fun f => Hom.comp f (base _ (horizontal (inclusion i))))
    ((classify _).mp he).1

theorem restrict_pull (p : Hom E B) (a : Hom X B) (g : Hom W X) :
    (morphism i p (a.comp g)).map =
      (morphism i p a).map.comp (Sec.extend (g.comp (down F p (a.comp g)))
        ⟨value F p (a.comp g), (Sec.var _ _).lies.trans
          (congrArg (fun f => Hom.comp f (down F p (a.comp g))) (code_pull F p a g))⟩) := rfl

theorem laws (p : Hom E B) (a : Hom X B) (g : Hom W (space D p a)) :
    p.comp (uncurry ((value D p a).comp g)) = (a.comp ((down D p a).comp g)).comp (fst W _) :=
  ((classify (b := noneOn (p := p) D (a.comp ((down D p a).comp g))) _).mp
    (((Sec.var _ _).pull g).lies.trans (code_pull D p a ((down D p a).comp g)).symm)).1

theorem lifts {Z : Double.{u}} (j : Hom Z W) (p : Hom E B) (a : Hom X B)
    (h : Lifts j (display (horizontal (inclusion i)) p)) :
    Lifts j (Fibers.total (morphism i p a)) := by
  intro t g e
  let d := (down D p a).comp g
  let b : Sec p (((a.comp d).comp (fst W (horiz (shape F)))).comp
      (base W (horizontal (inclusion i)))) :=
    ⟨uncurry ((value D p a).comp g),laws p a g⟩
  have k : (display (horizontal (inclusion i)) p).comp ((value F p a).comp t) = (name b).comp j := by
    rw [← Extension.name_pull]
    apply (classify _).mpr
    constructor
    · exact (laws p a t).trans (congrArg (fun f => (a.comp ((down D p a).comp f)).comp
        (fst _ (horiz (shape F)))) e)
    · exact congrArg (fun f => uncurry ((value D p a).comp f)) e
  obtain ⟨z,hz,hz'⟩ := h _ _ k
  have hh := (classify z).mp hz'
  have m : (maps F p).comp z = (code F p a).comp d := by
    rw [← code_pull]
    exact (classify _).mpr ⟨hh.1,Hom.ext fun z => False.elim z.2.property.2⟩
  refine ⟨Sec.extend d ⟨z,m⟩,?_,?_⟩
  · exact Hom.ext fun x => Subtype.ext (Prod.ext (congrArg (down D p a).app
      (Hom.at e.symm x)) (Hom.at hz x))
  · have v : (restrict (horizontal (inclusion i)) E).comp z = (value D p a).comp g := by
      refine (curry_uncurry _).symm.trans ((congrArg curry hh.2).trans (curry_uncurry _))
    exact Hom.ext fun x => Subtype.ext (Prod.ext rfl (Hom.at v x))

theorem uniqueCode {Y : Double.{u}} (f g : Hom Y (Parameters (empty D) (forget E))) :
    f = g := by
  apply Hom.ext; intro m n z
  exact Subtype.ext (Prod.ext (Hom.ext fun _ => (show ∀ a b : PUnit.{u+1}, a = b from fun _ _ => Subsingleton.elim _ _) _ _)
    (Hom.ext fun x => False.elim x.2.property.2))

def constantInverse (D : Shape I) (E : Double.{u}) :
    Hom (Double.power (horiz (shape D)) E) (space D (forget E) (.id terminal)) :=
  Sec.extend (forget _) ⟨.id _,uniqueCode _ _⟩

theorem left_inverse (D : Shape I) (E : Double.{u}) :
    (constantInverse D E).comp (value D (forget E) (.id terminal)) = .id _ :=
  Hom.ext fun _ => Subtype.ext (Prod.ext ((show ∀ a b : PUnit.{u+1}, a = b from fun _ _ => Subsingleton.elim _ _) _ _) rfl)

end RSTT.Simplicial.Split.Restriction
