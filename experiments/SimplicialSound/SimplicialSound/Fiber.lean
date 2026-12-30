import SimplicialSound.Retract

/-!
# Ordinary abstraction over a family of fixed-boundary sections

Represent an ordinary variable for an extension by the pullback of
restriction on powers. A program gives an arrow between these contexts
over the ambient parameters. The generic variable and substitution
give the beta and eta laws directly.
-/
namespace RSTT.Simplicial.Families.Sound
open Ordinary Transfer Transfer.Double Segal Segal.Split

universe u v w r
variable {n m i j : Nat} {B : Base theory n} {Γ : Ctx sig n m}
  {I J : Cube sig} {K : Shape I} {L : Shape J}
  {A : Ty sig n m} {h f : Tm sig n m} {t : Tm sig (n+1) m}
  {p q : Point sig n} {k : Split.Side}
  {W : Double.{w}} {V : Double.{v}} {X : Double.{u}} {Y : Double.{r}}

open Diagrams

namespace Fiber

variable {P Q R S : Double} {s : Hom P Q} {d : Hom R S}
  {b : Hom W (Double.power P X)} {a : Hom W (Double.power R X)}

abbrev family (s : Hom P Q) (b : Hom W (Double.power P X)) :=
  Sec.context (restrict s X) b

abbrev drop (s : Hom P Q) (b : Hom W (Double.power P X)) :=
  Sec.drop (restrict s X) b

def generic (s : Hom P Q) (b : Hom W (Double.power P X)) :
    Fill s (b.comp (drop s b)) :=
  asFill (Sec.var (restrict s X) b)

def extend (e : Hom V W) (v : Fill s (b.comp e)) : Hom V (family s b) :=
  Sec.extend e (asLift v)

def changeBase (s : Hom P Q) (b : Hom W (Double.power P X)) (e : Hom V W) :
    Hom (family s (b.comp e)) (family s b) :=
  extend (b := b) (e.comp (drop s (b.comp e))) (generic s _)

theorem extend_eta (e : Hom V (family s b)) :
    extend (b := b) ((drop s b).comp e) (Diagrams.pull (generic s b) e) = e := rfl

/-- Ordinary maps over the parameters, with domain and codomain
classified by their respective boundary conditions. -/
structure Arrow (s : Hom P Q) (d : Hom R S)
    (b : Hom W (Double.power P X)) (a : Hom W (Double.power R X)) where
  map : Hom (family s b) (family d a)
  square : (drop d a).comp map = drop s b

namespace Arrow

def app (y : Arrow s d b a) (e : Hom V W) (v : Fill s (b.comp e)) :
    Fill d (a.comp e) :=
  let j := y.map.comp (extend e v)
  let r := (asLift (generic d a)).pull j
  asFill ⟨r.map,r.lies.trans
    (congrArg (fun u => a.comp (Hom.comp u (extend e v))) y.square)⟩

theorem beta (y : Arrow s d b a) (e : Hom V W) (v : Fill s (b.comp e)) :
    extend (b := a) e (y.app e v) = y.map.comp (extend e v) := by
  apply Hom.ext
  intro m n z
  apply Subtype.ext
  exact Prod.ext (Hom.at y.square ((extend e v).app z)).symm rfl

theorem eta (y : Arrow s d b a) :
    extend (b := a) (drop s b) (y.app (drop s b) (generic s b)) = y.map := by
  rw [beta]
  rfl

end Arrow
end Fiber

namespace Program

variable {C : Shape I} {F : Shape J}
  {src : Shape.Inclusion theory F L} {dst : Shape.Inclusion theory C K}
  {b : Hom W (Double.power (geo F) X)} {a : Hom W (Double.power (geo C) X)}
  (c : Program src dst f)

def subst (τ : TSub sig n m j) : Program src dst (f.sub τ) :=
  ⟨c.tree,c.full,c.rim,(congrArg (Tm.sub τ) c.raw).trans (lambda_sub _ _ _)⟩

def rebase (σ : PSub sig n j) : Program src dst (f.ps σ) :=
  ⟨c.tree,c.full,c.rim,(congrArg (Tm.ps σ) c.raw).trans (lambda_ps _ _ _)⟩

/-- The boundary equation after simultaneous substitution of the
ambient parameters. -/
theorem rimPull (h : pre c.rim b = a) (e : Hom V W) :
    pre c.rim (b.comp e) = a.comp e :=
  (pre_natural c.rim b e).trans (congrArg (fun z => Hom.comp z e) h)

def abstract (h : pre c.rim b = a) : Fiber.Arrow (embed src) (embed dst) b a :=
  let i := Fiber.drop (embed src) b
  ⟨Fiber.extend (b := a) i (c.applyTo (c.rimPull h i) (Fiber.generic (embed src) b)),rfl⟩

theorem beta (h : pre c.rim b = a) (e : Hom V W) (v : Fill (embed src) (b.comp e)) :
    (c.abstract h).app e v = c.applyTo (c.rimPull h e) v :=
  Sec.ext (pre_natural c.full (Fiber.generic (embed src) b).map (Fiber.extend e v)).symm

theorem changeBase (h : pre c.rim b = a) (e : Hom V W) :
    (c.abstract h).map.comp (Fiber.changeBase (embed src) b e) =
    (Fiber.changeBase (embed dst) a e).comp (c.abstract (c.rimPull h e)).map := by
  apply Hom.ext
  intro m n z
  apply Subtype.ext
  exact Prod.ext rfl
    (Hom.at (pre_natural c.full (Fiber.generic (embed src) b).map
      (Fiber.changeBase (embed src) b e)).symm z)

/-- Changing the program by a raw simultaneous substitution, then
applying it, agrees with substituting its input and output together. -/
theorem subst_beta (τ : TSub sig n m j) (h : pre c.rim b = a) (e : Hom V W)
    (v : Fill (embed src) b) :
    ((c.subst τ).abstract h).app e (Diagrams.pull v e) = Diagrams.pull (c.applyTo h v) e := by
  exact (c.beta h e (Diagrams.pull v e)).trans (c.natural h v e)

theorem rebase_beta (σ : PSub sig n j) (h : pre c.rim b = a) (e : Hom V W)
    (v : Fill (embed src) b) :
    ((c.rebase σ).abstract h).app e (Diagrams.pull v e) = Diagrams.pull (c.applyTo h v) e := by
  exact (c.beta h e (Diagrams.pull v e)).trans (c.natural h v e)

end Program

/-- The ordinary equation in the slice, with the diagram h *variable*
and the boundary b supplied by its interpretation. -/
theorem slice_equation (c : IsType B Γ A) (d : HasType B Γ h (.diagram k.rim A))
    (b : Boundary k W X) :
    ((reverseChecked c d).program.abstract (hat_diag b)).map.comp
      ((forwardChecked c d).program.abstract (b := b) rfl).map = .id _ := by
  let g := (forwardChecked c d).program
  let f := (reverseChecked c d).program
  let e := Fiber.drop (embed (spine k)) b
  let t := Fiber.generic (embed (spine k)) b
  have z : (f.abstract (hat_diag b)).app e ((g.abstract (b := b) rfl).app e t) = t := by
    erw [Program.beta,Program.beta]
    apply Sec.ext
    change pre (backPlan k) (pre (fullPlan k) t.map) = _
    exact congrArg Sec.map (retract (k := k) (b := b.comp e) t)
  have y := congrArg (Fiber.extend (b := b) e) z
  erw [Fiber.Arrow.beta,Fiber.Arrow.beta] at y
  exact y

end RSTT.Simplicial.Families.Sound
