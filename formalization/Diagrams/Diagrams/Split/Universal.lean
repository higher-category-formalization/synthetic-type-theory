import Diagrams.Split.Localized

/-! The universal parameters of weak relative function extensionality.
The two inputs are a boundary and a contraction of the family. -/
namespace RSTT.Simplicial.Split.Weak
open Transfer Double Families Families.Extension
universe u
variable {B E W X : Double.{u}} {K L : Double.{0}}
  {p : Hom E B} {i : Hom K L} {a : Hom (prod W L) B}

def family (i : Hom K L) (p : Hom E B) :=
  uncurry (Sec.drop (postAt K p) (restrict i B))

def boundary (i : Hom K L) (p : Hom E B) :
    Sec p ((family i p).comp (base (Parameters i p) i)) :=
  ⟨uncurry (Sec.var (postAt K p) (restrict i B)).map,
    congrArg uncurry (Sec.var (postAt K p) (restrict i B)).lies⟩

theorem generic (i : Hom K L) (p : Hom E B) :
    name (boundary i p) = .id _ := by
  unfold name boundary family
  apply Hom.ext; intro m n z
  apply Subtype.ext
  exact Prod.ext (Hom.at (curry_uncurry _) z) (Hom.at (curry_uncurry _) z)

theorem evaluate (b : Sec p (a.comp (base W i))) :
    (family i p).comp (over (name b) L) = a := uncurry_curry a

variable (i) (P : Paths p) (Q : Paths (display i p))
abbrev test := curry (Paths.code p (family i p))
abbrev hypotheses := Sec.context (postAt L P.predicate) (test i (p := p))
abbrev projection := Sec.drop (postAt L P.predicate) (test i (p := p))

def witness : P.Contr ((family i p).comp (over (projection i P) L)) := by
  let d := projection i P
  let h := Sec.var (postAt L P.predicate) (test i (p := p))
  refine ⟨uncurry h.map,?_⟩
  rw [Paths.code_pull]
  exact (congrArg uncurry h.lies).trans
    (congrArg (fun f => Hom.comp f (over d L)) (uncurry_curry (Paths.code p (family i p))))

abbrev Solution := Q.Contr (projection i P)

variable {i P Q}

def parameters (b : Sec p (a.comp (base W i))) (c : P.Contr a) : Hom W (hypotheses i P) :=
  Sec.extend (name b) ⟨curry c.map,by
    change curry (P.predicate.comp c.map) = _
    rw [c.lies]
    have h := Paths.code_pull p (family i p) (over (name b) L)
    rw [evaluate b] at h
    exact (congrArg curry h).trans (curry_pre _ _)⟩

def act (s : Solution i P Q) (b : Sec p (a.comp (base W i))) (c : P.Contr a) :
    Q.Contr (name b) :=
  ⟨s.map.comp (parameters b c),((s.pull (parameters b c)).lies).trans (Paths.code_pull _ _ _).symm⟩

def change (c : P.Contr a) (g : Hom X W) : P.Contr (a.comp (over g L)) :=
  ⟨c.map.comp (over g L),(c.pull _).lies.trans (Paths.code_pull _ _ _).symm⟩

theorem natural (s : Solution i P Q) (b : Sec p (a.comp (base W i))) (c : P.Contr a)
    (g : Hom X W) :
    (act s (a := a.comp (over g L)) (b.pull (over g K)) (change c g)).map =
      (act s b c).map.comp g := by
  apply Hom.ext; intro k l z
  exact congrArg s.map.app <| Subtype.ext (Prod.ext (Hom.at (Extension.name_pull b g) z)
    (Hom.at (curry_pre g c.map) z))

/- Shape abstraction of a contraction is the input of 4.6. It
suffices to read the body, so this also allows a prescribed boundary. -/
variable {J : Double.{0}} {j : Hom J L}

def argument (r : Sec P.predicate ((Paths.code p a).comp (base W j))) :
    P.Contr (a.comp (over (Sec.drop (display j P.predicate) (name r)) L)) := by
  let g := Sec.drop (display j P.predicate) (name r)
  let t : Term (i := j) (a := (Paths.code p a).comp (over g L)) (r.pull (over g J)) :=
    ⟨(Sec.var _ _).map,((Sec.var (display j P.predicate) (name r)).lies).trans
      (Extension.name_pull r g).symm⟩
  exact ⟨(openBody t).sectionOn.map,(openBody t).sectionOn.lies.trans (Paths.code_pull _ _ _).symm⟩

abbrev arrow (Q : Paths (display i p)) (b : Sec p (a.comp (base W i)))
    (r : Sec P.predicate ((Paths.code p a).comp (base W j))) :=
  Sec (function (display j P.predicate) Q.predicate)
    (encode (p := display j P.predicate) (a := name r)
      ((Paths.code _ (name b)).comp (Sec.drop _ _))).map

def relativeFunext (s : Solution i P Q) (b : Sec p (a.comp (base W i)))
    (r : Sec P.predicate ((Paths.code p a).comp (base W j))) : arrow Q b r := by
  let g := Sec.drop (display j P.predicate) (name r)
  let u := act s (a := a.comp (over g L)) (b.pull (over g K)) (argument r)
  refine lam ⟨u.map,u.lies.trans ?_⟩
  rw [Extension.name_pull,Paths.code_pull]

end RSTT.Simplicial.Split.Weak
