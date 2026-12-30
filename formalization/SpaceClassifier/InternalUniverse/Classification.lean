import InternalUniverse.Universe

/-!
# Classification as an actual pullback

The classifier chooses its name and a pullback comparison once on the
parameter object. Terms in any context can then be coded and decoded.
-/

namespace RSTT.Simplicial.Families.Universe
open Transfer Transfer.Double
universe u v w r s t h
variable {E : Double.{v}} {P : Double.{w}} {D : Double.{r}} {C : Double.{s}}
  {p : Hom E P} {d : Hom D C} {W : Double.{t}} {V : Double.{h}}

/-- A pullback square from p to d with specified inverses on fibers. -/
structure Classification (p : Hom E P) (d : Hom D C) where
  name : Hom P C
  tag : Hom E D
  comm : d.comp tag = name.comp p
  solve : ∀ {m n} (y : P.level m n) (z : D.level m n), d.app z = name.app y → E.level m n
  over : ∀ {m n} (y : P.level m n) (z h), p.app (solve y z h) = y
  tagged : ∀ {m n} (y : P.level m n) (z h), tag.app (solve y z h) = z
  ext : ∀ {m n} (x x' : E.level m n), p.app x = p.app x' → tag.app x = tag.app x' → x = x'

namespace Classification
variable (F : Classification p d) {a : Hom W P}

def encode (x : Sec p a) : Sec d (F.name.comp a) where
  map := F.tag.comp x.map
  lies := by
    apply Hom.ext
    intro m n z
    exact (Hom.at F.comm (x.map.app z)).trans (congrArg F.name.app (Hom.at x.lies z))

def decode (x : Sec d (F.name.comp a)) : Sec p a where
  map := {
    app := fun z => F.solve (a.app z) (x.map.app z) (Hom.at x.lies z)
    nat := by
      intro k l m n i j z
      apply F.ext
      · erw [F.over, p.nat, F.over, a.nat]
      · erw [F.tagged, F.tag.nat, F.tagged, x.map.nat] }
  lies := Hom.ext fun _ => F.over _ _ _

theorem beta (x : Sec p a) : F.decode (F.encode x) = x :=
  Sec.ext (Hom.ext fun z =>
    F.ext _ _ ((F.over _ _ _).trans (Hom.at x.lies z).symm) (F.tagged _ _ _))

theorem eta (x : Sec d (F.name.comp a)) : F.encode (F.decode x) = x :=
  Sec.ext (Hom.ext fun _ => F.tagged _ _ _)

theorem encode_pull (x : Sec p a) (g : Hom V W) :
    F.encode (x.pull g) = (F.encode x).pull g := rfl

theorem decode_pull (x : Sec d (F.name.comp a)) (g : Hom V W) :
    F.decode (a := a.comp g) (x.pull g) = (F.decode x).pull g := rfl

/-- The total object E is the chosen pullback, up to isomorphism over P. -/
def comparison : Double.Equiv E (Sec.context d F.name) where
  hom := Sec.extend p ⟨F.tag,F.comm⟩
  inv := (F.decode (Sec.var d F.name)).map
  left _ := F.ext _ _ (F.over _ _ _) (F.tagged _ _ _)
  right _ := Subtype.ext (Prod.ext (F.over _ _ _) (F.tagged _ _ _))

theorem comparison_over : (Sec.drop d F.name).comp F.comparison.hom = p := rfl

/-- A chosen pullback of a small display has small fibers. -/
def present (S : Presentation.{u} d) : Presentation.{u} p where
  Slot y := S.Slot (F.name.app y)
  read y x := F.solve y (S.read _ x) (S.over _ x)
  over _ _ := F.over _ _ _
  write _ e h := S.write _ (F.tag.app e)
    ((Hom.at F.comm e).trans (congrArg F.name.app h))
  read_write y e h := F.ext _ _ ((F.over _ _ _).trans h.symm)
    ((F.tagged _ _ _).trans (S.read_write _ _ _))
  inj := by
    intro m n y x x' h
    apply S.inj
    exact (F.tagged y (S.read _ x) (S.over _ x)).symm.trans
      ((congrArg F.tag.app h).trans (F.tagged y (S.read _ x') (S.over _ x')))

end Classification

namespace Presentation
variable (S : Presentation.{u} p) {m n k l : Nat}

/-- Turn a presentation into a code over a rectangle in P. The chosen
fiber representatives are arbitrary. The inverse laws supply functoriality. -/
def localCode (f : Hom (rectangle m n) P) : Code.{u} m n where
  slot z := S.Slot (f.app z)
  res a b z x := S.write _ (E.pull a b (S.read (f.app z) x)) (by
    rw [p.nat, S.over, f.nat])
  id z x := S.inj _ ((S.read_write _ _ _).trans (E.id _))
  comp a b c d z x := S.inj _ (by erw [S.read_write, S.read_write, S.read_write, E.comp])

def chart (y : P.level m n) : Hom (rectangle m n) P where
  app z := P.pull z.1 z.2 y
  nat a b z := (P.comp z.1 z.2 a b y).symm

theorem chart_pull (a : Arrow k m) (b : Arrow l n) (y : P.level m n) :
    chart (P.pull a b y) = (chart y).comp (post a b) :=
  Hom.ext fun _ => P.comp _ _ _ _ y

def classify : Hom P U.{u} where
  app y := S.localCode (chart y)
  nat a b y := congrArg S.localCode (chart_pull a b y)

/-- Pair a whole chart with a chosen element of its top fiber. -/
def element (f : Hom (rectangle m n) P) (e : E.level m n) (h : p.app e = f.app (top m n)) :
    Total.{u}.level m n :=
  ⟨S.localCode f, S.write _ e h⟩

theorem element_nat (a : Arrow k m) (b : Arrow l n)
    (f : Hom (rectangle m n) P) (e : E.level m n) (h : p.app e = f.app (top m n)) :
    Total.pull a b (S.element f e h) =
      S.element (f.comp (post a b)) (E.pull a b e)
        ((p.nat a b e).trans ((congrArg (P.pull a b) h).trans (f.nat a b _).symm)) := by
  apply congrArg (Sigma.mk (S.localCode (f.comp (post a b))))
  apply S.inj
  dsimp only [element, localCode]
  erw [S.read_write, S.read_write, S.read_write]

theorem element_congr {f g : Hom (rectangle m n) P} {e : E.level m n}
    {h : p.app e = f.app (top m n)} {h' : p.app e = g.app (top m n)} (eq : f = g) :
    S.element f e h = S.element g e h' := by
  cases eq
  rfl

def tag : Hom E Total.{u} where
  app e := S.element (chart (p.app e)) e (P.id _).symm
  nat a b e := by
    erw [S.element_nat]
    apply S.element_congr
    rw [p.nat, chart_pull]

theorem tag_read (y : P.level m n) (x : S.Slot ((chart y).app (top m n))) :
    S.tag.app (S.read _ x) = small.read (S.classify.app y) x := by
  have h : p.app (S.read _ x) = y := (S.over _ x).trans (P.id _)
  refine Eq.trans (S.element_congr (h' := S.over _ x) (congrArg chart h)) ?_
  apply congrArg (Sigma.mk (S.classify.app y))
  apply S.inj
  exact S.read_write _ _ _

def solve (y : P.level m n) (z : Total.{u}.level m n) (h : generic.app z = S.classify.app y) :
    E.level m n :=
  S.read ((chart y).app (top m n)) (small.write (S.classify.app y) z h)

theorem solve_tag (y : P.level m n) (x : E.level m n) (h : p.app x = y) :
    S.solve y (S.tag.app x) (congrArg S.classify.app h) = x := by
  cases h
  exact S.read_write _ _ _

def classification : Classification p generic.{u} where
  name := S.classify
  tag := S.tag
  comm := rfl
  solve := S.solve
  over y z h := (S.over _ _).trans (P.id y)
  tagged y z h := (S.tag_read y (small.write (S.classify.app y) z h)).trans
    (small.read_write _ _ _)
  ext x x' hp ht := by
    have h := S.solve_tag _ x hp
    have h' := S.solve_tag _ x' rfl
    refine h.symm.trans (Eq.trans ?_ h')
    exact (show ∀ (z z' : Total.level _ _) (h h'), z = z' →
        S.solve (p.app x') z h = S.solve (p.app x') z' h' by
      intro z z' h h' eq; cases eq; rfl) _ _ _ _ ht

end Presentation
theorem classified_iff (p : Hom E P) :
    Nonempty (Classification p generic.{u}) ↔ Nonempty (Presentation.{u} p) :=
  ⟨fun ⟨F⟩ => ⟨F.present small⟩, fun ⟨S⟩ => ⟨S.classification⟩⟩

end RSTT.Simplicial.Families.Universe
