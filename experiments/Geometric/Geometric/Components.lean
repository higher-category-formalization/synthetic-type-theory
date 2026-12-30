import Geometric.Functors

/-!
# Transformation extensionality (RS 6.3–6.4)

For arbitrary parameter W, exchange the power by A with an extension
along i : K → L. The left side has target B^A, the right side has
context W × A. Both have a specified boundary. A can be a horizontal
shape or any bisimplicial set.
-/
namespace RSTT.Simplicial.Transfer.Geometric.Components
open Double Families Diagrams
universe u v w r s t
variable {K : Double.{u}} {L : Double.{v}} {W : Double.{w}}
  {A : Double.{r}} {B : Double.{s}} {V : Double.{t}}

def swap (W A L : Double) : Hom (prod (prod W A) L) (prod (prod W L) A) where
  app z := ((z.1.1,z.2),z.1.2)
  nat _ _ _ := rfl

def read (z : Hom W (Double.power L (Double.power A B))) :
    Hom (prod W A) (Double.power L B) :=
  curry ((uncurry (uncurry z)).comp (swap W A L))

def pack (z : Hom (prod W A) (Double.power L B)) :
    Hom W (Double.power L (Double.power A B)) :=
  curry (curry ((uncurry z).comp (swap W L A)))

theorem read_pack (z : Hom (prod W A) (Double.power L B)) : read (pack z) = z := by
  unfold read pack
  rw [uncurry_curry, uncurry_curry]
  exact curry_uncurry z

theorem pack_read (z : Hom W (Double.power L (Double.power A B))) : pack (read z) = z := by
  unfold read pack
  rw [uncurry_curry]
  exact (congrArg curry (curry_uncurry (uncurry z))).trans (curry_uncurry _)

theorem read_natural (z : Hom W (Double.power L (Double.power A B))) (f : Hom V W) :
    read (z.comp f) = (read z).comp (over f A) :=
  curry_pre (over f A) ((uncurry (uncurry z)).comp (swap W A L))

theorem pack_natural (z : Hom (prod W A) (Double.power L B)) (f : Hom V W) :
    pack (z.comp (over f A)) = (pack z).comp f :=
  (congrArg curry (curry_pre (over f L) ((uncurry z).comp (swap W L A)))).trans (curry_pre _ _)

variable {i : Hom K L} {h : Hom W (Double.power K (Double.power A B))}

theorem read_restrict (z : Hom W (Double.power L (Double.power A B))) :
    read ((restrict i (Double.power A B)).comp z) = (restrict i B).comp (read z) := rfl

theorem pack_restrict (z : Hom (prod W A) (Double.power L B)) :
    pack ((restrict i B).comp z) = (restrict i (Double.power A B)).comp (pack z) :=
  congrArg curry (curry_pre (base W i) ((uncurry z).comp (swap W L A)))

def components (t : Fill i h) : Fill i (read h) :=
  asFill ⟨read t.map, (read_restrict _).symm.trans (congrArg read (asLift t).lies)⟩

def assemble (t : Fill i (read h)) : Fill i h :=
  asFill ⟨pack t.map, (pack_restrict _).symm.trans
    ((congrArg pack (asLift t).lies).trans (pack_read _))⟩

theorem beta (t : Fill i (read h)) : components (assemble (h := h) t) = t :=
  Sec.ext (read_pack _)

theorem eta (t : Fill i h) : assemble (components t) = t := Sec.ext (pack_read _)

theorem natural (t : Fill i h) (f : Hom V W) :
    (components (pull t f)).map = (pull (components t) (over f A)).map :=
  read_natural _ f

/-- The same exchange transfers strict filling to the entire function
object. This gives vertical composition by applying it to the 2-horn. -/
def powerInverse (A : Double.{r}) (s : Inverse (restrict i B)) :
    Inverse (restrict i (Double.power A B)) := by
  let v := Double.power K (Double.power A B)
  let g := pack (s.inv.comp (read (Hom.id v)))
  refine ⟨g,?_,?_⟩
  · have e : g.comp (restrict i (Double.power A B)) =
        pack (s.inv.comp (read (restrict i (Double.power A B)))) := by
      unfold g
      rw [← pack_natural]
      exact congrArg pack (congrArg (Hom.comp s.inv)
        (read_natural (Hom.id v) (restrict i (Double.power A B))).symm)
    rw [e]
    have h : s.inv.comp (read (restrict i (Double.power A B))) = read (Hom.id _) :=
      Hom.ext fun z => Hom.at s.left ((read (Hom.id _)).app z)
    rw [h,pack_read]
  · have h : (restrict i B).comp (s.inv.comp (read (Hom.id v))) = read (Hom.id v) :=
      Hom.ext fun z => Hom.at s.right ((read (Hom.id v)).app z)
    exact (pack_restrict _).symm.trans ((congrArg pack h).trans (pack_read _))

end RSTT.Simplicial.Transfer.Geometric.Components
