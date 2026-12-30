import InternalUniverse.Closure

/-!
# Restricting the classifier by local lifting tests

For a family of maps into representable rectangles, the right lifting
property can be detected on individual codes. This constructs a generic
map *with* that property. Fibrancy of the object of codes is separate.
-/

namespace RSTT.Simplicial.Families.Universe
open Transfer Transfer.Double Presentation
universe u v w r s t h
variable {E : Double.{v}} {P : Double.{w}} {D : Double.{r}} {C : Double.{s}}
  {p : Hom E P} {d : Hom D C} {W : Double.{t}} {V : Double.{h}} {m n k l : Nat}

/-- Lifting above one specified base map. -/
def ExtendsOver (p : Hom E P) (a : Hom W P) (i : Hom V W) : Prop :=
  ∀ x : Sec p (a.comp i), ∃ y : Sec p a, y.pull i = x

theorem lifts_iff (i : Hom V W) (p : Hom E P) :
    Lifts i p ↔ ∀ a : Hom W P, ExtendsOver p a i := by
  constructor
  · intro h a x
    obtain ⟨y,e,g⟩ := h x.map a x.lies
    exact ⟨⟨y,g⟩,Sec.ext e⟩
  · intro h f g e
    obtain ⟨y,h⟩ := h g ⟨f,e⟩
    exact ⟨y.map,congrArg Sec.map h,y.lies⟩

theorem Classification.extendsOver (F : Classification p d) (a : Hom W P) (i : Hom V W) :
    ExtendsOver p a i ↔ ExtendsOver d (F.name.comp a) i := by
  constructor
  · intro h x
    obtain ⟨y,e⟩ := h (F.decode (a := a.comp i) x)
    exact ⟨F.encode y, (F.encode_pull y i).symm.trans
      ((congrArg F.encode e).trans (F.eta _))⟩
  · intro h x
    obtain ⟨y,e⟩ := h (F.encode x)
    exact ⟨F.decode y, (F.decode_pull y i).symm.trans
      ((congrArg (F.decode (a := a.comp i)) e).trans (F.beta _))⟩

/-- The ordinary chosen pullback comes with its tautological classification. -/
def pullback (p : Hom E P) (a : Hom W P) : Classification (Sec.drop p a) p where
  name := a
  tag := (Sec.var p a).map
  comm := (Sec.var p a).lies
  solve y z h := ⟨(y,z),h⟩
  over _ _ _ := rfl
  tagged _ _ _ := rfl
  ext _ _ e h := Subtype.ext (Prod.ext e h)

/-- Factor a classified display through a pullback of its classifier. -/
def Classification.factor (F : Classification p d) (a : Hom W C)
    (b : Hom P W) (e : F.name = a.comp b) : Classification p (Sec.drop d a) where
  name := b
  tag := Sec.extend (b.comp p) ⟨F.tag,
    F.comm.trans (congrArg (fun f => Hom.comp f p) e)⟩
  comm := rfl
  solve y z h := F.solve y z.val.2
    (z.property.trans ((congrArg a.app h).trans (Hom.at e y).symm))
  over _ _ _ := F.over _ _ _
  tagged _ _ h := Subtype.ext (Prod.ext
    ((congrArg b.app (F.over _ _ _)).trans h.symm) (F.tagged _ _ _))
  ext x y hp ht := F.ext x y hp (congrArg (fun z => z.val.2) ht)

theorem chart_top (f : Hom (rectangle m n) P) : chart (f.app (top m n)) = f :=
  Hom.ext fun z => (f.nat z.1 z.2 (top m n)).symm

theorem chart_post (g : Hom P C) (y : P.level m n) :
    chart (g.app y) = g.comp (chart y) :=
  Hom.ext fun z => (g.nat z.1 z.2 y).symm

structure Tests where
  Index : Type
  m : Index → Nat
  n : Index → Nat
  domain : Index → Double.{0}
  inc : ∀ j, Hom (domain j) (rectangle (m j) (n j))

namespace Tests
variable (T : Tests)

def Pass (p : Hom E P) : Prop := ∀ j, Lifts (T.inc j) p

theorem pull (F : Classification p d) (h : T.Pass d) : T.Pass p :=
  fun j => (lifts_iff _ _).mpr fun a =>
    (F.extendsOver a _).mpr ((lifts_iff _ _).mp (h j) _)

/-- Include all restrictions of the rectangle so that good codes form a subobject. -/
def Good (x : U.{u}.level m n) : Prop :=
  ∀ j (a : Arrow (T.m j) m) (b : Arrow (T.n j) n),
    ExtendsOver generic (chart x |>.comp (post a b)) (T.inc j)

theorem stable {x : U.{u}.level m n} (h : T.Good x) (a : Arrow k m) (b : Arrow l n) :
    T.Good (U.pull a b x) := by
  intro j c d
  rw [chart_pull]
  exact h j (a.comp c) (b.comp d)

/-- Codes for displays passing the tests. -/
def codes : Double.{u+1} where
  level m n := {x : U.{u}.level m n // T.Good x}
  pull a b x := ⟨U.pull a b x.val,T.stable x.property a b⟩
  id _ := rfl
  comp _ _ _ _ _ := rfl

def inclusion : Hom (codes.{u} T) U.{u} := ⟨fun x => x.val, fun _ _ _ => rfl⟩

/-- The restricted display. -/
def family := Sec.drop generic.{u} T.inclusion

def smallFamily : Presentation.{u} (family.{u} T) :=
  (pullback generic T.inclusion).present small

theorem generic_pass : T.Pass (family.{u} T) := by
  intro j
  apply (lifts_iff _ _).mpr
  intro f
  apply ((pullback generic T.inclusion).extendsOver f (T.inc j)).mpr
  have h := (f.app (top _ _)).property j (.id _) (.id _)
  have e : chart ((T.inclusion.comp f).app (top _ _)) = T.inclusion.comp f := chart_top _
  change ExtendsOver generic (chart ((T.inclusion.comp f).app (top _ _))) _ at h
  rw [e] at h
  exact h

theorem good_name (F : Classification p generic.{u}) (h : T.Pass p) (y : P.level m n) :
    T.Good (F.name.app y) := by
  intro j a b
  rw [chart_post]
  exact (F.extendsOver ((chart y).comp (post a b)) _).mp ((lifts_iff _ _).mp (h j) _)

def classify (S : Presentation.{u} p) (h : T.Pass p) :
    Classification p (family.{u} T) :=
  S.classification.factor T.inclusion
    ⟨fun y => ⟨S.classify.app y,T.good_name S.classification h y⟩,
      fun a b y => Subtype.ext (S.classify.nat a b y)⟩ rfl

theorem classified (p : Hom E P) :
    Nonempty (Classification p (family.{u} T)) ↔ Nonempty (Presentation.{u} p) ∧ T.Pass p :=
  ⟨fun ⟨F⟩ => ⟨⟨F.present T.smallFamily⟩,T.pull F T.generic_pass⟩,
    fun ⟨⟨S⟩,h⟩ => ⟨T.classify S h⟩⟩

/-- One geometric premise suffices. The generic extension display itself
must pass the tests. Closure for all context substitutions follows. -/
def close {L : Double.{0}} (i : Hom W L)
    (h : T.Pass (Extension.display i (family.{u} T))) :
    Closure i (family.{u} T) (family.{u} T) :=
  T.classify (T.smallFamily.extension i) h

end Tests
end RSTT.Simplicial.Families.Universe
