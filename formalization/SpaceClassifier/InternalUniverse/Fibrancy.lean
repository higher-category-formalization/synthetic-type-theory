import InternalUniverse.Realignment
import InternalUniverse.Geometry

/-!
# Fibrancy of the code object and extension of displays

Realignment isolates the residual geometry. To extend a map into the
codes one only needs to extend a small display up to a pullback square,
without specifying a classifying map over the larger object.
-/

namespace RSTT.Simplicial.Families.Universe
open Transfer Transfer.Double
universe u v
variable {A B : Double.{0}} {i : Hom A B}

theorem Image.inj (im : Image i) {m n : Nat} {x x' : A.level m n}
    (h : i.app x = i.app x') : x = x' := by
  have e := congrArg (fun y => (im.find y).map Subtype.val) h
  rw [im.hit, im.hit] at e
  exact Option.some.inj e

/-- Composing with an inclusion leaves the original total object in
place and creates empty fibers off the image. -/
def emptyOutside (im : Image i) {E : Double.{v}} (p : Hom E A) :
    Classification p (i.comp p) where
  name := i
  tag := .id _
  comm := rfl
  solve _ e _ := e
  over _ _ h := im.inj h
  tagged _ _ _ := rfl
  ext _ _ _ h := h

/-- Small fibers compose, even when the shared base lies in a higher level. -/
def Presentation.compose {E D C : Double} {p : Hom E D} {q : Hom D C}
    (S : Presentation.{u} p) (R : Presentation.{v} q) :
    Presentation.{max u v} (q.comp p) where
  Slot z := Σ y : R.Slot z, S.Slot (R.read z y)
  read z x := S.read (R.read z x.1) x.2
  over z x := (congrArg q.app (S.over (R.read z x.1) x.2)).trans (R.over _ _)
  write z x h := ⟨R.write z (p.app x) h,S.write _ x (R.read_write _ _ _).symm⟩
  read_write _ _ _ := S.read_write _ _ _
  inj := by
    intro m n z x x' h
    obtain ⟨y,t⟩ := x
    obtain ⟨y',t'⟩ := x'
    have e := R.inj z (x := y) (x' := y') ((S.over _ t).symm.trans
      ((congrArg p.app h).trans (S.over _ t')))
    cases e
    exact congrArg (Sigma.mk y) (S.inj _ h)

/-- The unrestricted code object admits lifts even against walls.
The corresponding generic map has no such claim. -/
theorem unrestricted (im : Image i) : Lifts i (unique U.{u}) := by
  intro a g _
  let p := Sec.drop generic a
  let F := emptyOutside im p
  let S := ((pullback generic a).present small).compose (direct i)
  exact ⟨(Align.realign F im S).classify,Align.names F im S,terminal _ _⟩

namespace Tests
variable (T : Tests)

/-- Extend a display up to isomorphism with a pullback. -/
def ExtendsDisplay (i : Hom A B) {E : Double.{v}} (p : Hom E A) : Prop :=
  ∃ (D : Double.{u+1}) (q : Hom D B), Nonempty (Presentation.{u} q) ∧ T.Pass q ∧
    ∃ F : Classification p q, F.name = i

/-- No code, tag, or equality of classifiers appears in this condition. -/
def ExtendsAll (i : Hom A B) : Prop :=
  ∀ ⦃E : Double.{u+1}⦄ (p : Hom E A), Nonempty (Presentation.{u} p) →
    T.Pass p → ExtendsDisplay.{u} T i p

theorem extend_of_lifts (h : Lifts i (unique (codes.{u} T)))
    {E : Double.{v}} (p : Hom E A) (S : Presentation.{u} p) (hp : T.Pass p) :
    ExtendsDisplay.{u} T i p := by
  let F := T.classify S hp
  obtain ⟨b,e,_⟩ := h F.name (unique B) (terminal _ _)
  let G := pullback T.family b
  exact ⟨_,Sec.drop T.family b,⟨G.present T.smallFamily⟩,
    T.pull G T.generic_pass,F.factor b i e.symm,rfl⟩

theorem lifts_of_extend (im : Image i) (h : ExtendsAll.{u} T i) :
    Lifts i (unique (codes.{u} T)) := by
  intro a g _
  let c := T.inclusion.comp a
  let G := (pullback generic c).factor T.inclusion a rfl
  obtain ⟨D,q,⟨S⟩,hq,F,e⟩ := h (Sec.drop generic c)
    ⟨G.present T.smallFamily⟩ (T.pull G T.generic_pass)
  let j : Image F.name := e.symm ▸ im
  let R := Align.realign F j S
  refine ⟨(T.classify R hq).name,?_,terminal _ _⟩
  rw [← e]
  exact Hom.ext fun x => Subtype.ext (Hom.at (Align.names F j S) x)

theorem codes_lift (im : Image i) :
    Lifts i (unique (codes.{u} T)) ↔ ExtendsAll.{u} T i :=
  ⟨fun h _ p ⟨S⟩ hp => T.extend_of_lifts h p S hp,T.lifts_of_extend im⟩

/-- The tests specifying a class of displays and the ones testing
fibrancy of the code object may be different. -/
theorem codes_pass (R : Tests) (im : ∀ j, Image (R.inc j)) :
    R.Pass (unique (codes.{u} T)) ↔ ∀ j, ExtendsAll.{u} T (R.inc j) :=
  forall_congr' fun j => T.codes_lift (im j)

end Tests

def wallImage (m n : Nat) : Image (boundaryMap m n) where
  find z := by
    letI := Weighted.decideMisses z.1
    letI := Weighted.decideMisses z.2
    exact if h : misses z.1 ∨ misses z.2 then some ⟨⟨z,h⟩,rfl⟩ else none
  hit x := by
    split
    · rfl
    · next h => exact False.elim (h x.property)

def decideHorn {m n : Nat} (j : Fin (n+2)) (a : Arrow m (n+1)) :
    Decidable ((Weighted.hornPart j).test a) := by
  change Decidable (∃ k, k ≠ j ∧ ∀ z, a z ≠ k)
  infer_instance

def hornImage (m n : Nat) (j : Fin (n+2)) : Image (hornMap m n j) where
  find z := by
    letI := Weighted.decideMisses z.1
    letI := decideHorn j z.2
    exact if h : misses z.1 ∨ (Weighted.hornPart j).test z.2 then some ⟨⟨z,h⟩,rfl⟩ else none
  hit x := by
    split
    · rfl
    · next h => exact False.elim (h x.property)

/-- Extending the identity display on a horn by empty fibers gives the
horn inclusion itself. A lift against that inclusion would hit the top
simplex, which lies on neither of the two pieces. -/
theorem empty_outside_fails (m n : Nat) (j : Fin (n+2)) :
    ¬ HornTest ((hornMap m n j).comp (.id _)) := by
  intro h
  obtain ⟨s,_,e⟩ := h m n j (.id _) (.id _) rfl
  have eq : (s.app (top m (n+1))).val = top m (n+1) := Hom.at e _
  have htop : misses (top m (n+1)).1 ∨ (Weighted.hornPart j).test (top m (n+1)).2 :=
    eq ▸ (s.app (top m (n+1))).property
  rcases htop with ⟨k,hk⟩ | ⟨k,_,hk⟩
  · exact hk k rfl
  · exact hk k rfl

/-- Raise the level of representatives without changing a display. -/
def Presentation.lift {E D : Double} {p : Hom E D} (S : Presentation.{u} p) :
    Presentation.{max u v} p where
  Slot y := ULift.{v} (S.Slot y)
  read y x := S.read y x.down
  over y x := S.over y x.down
  write y e h := ⟨S.write y e h⟩
  read_write y e h := S.read_write y e h
  inj := by
    intro m n y x x' h
    exact congrArg ULift.up (S.inj y h)

/-- The unrestricted family cannot itself interpret a type over U in
a model that requires HornTest. Otherwise every classified display would
inherit the test, including a horn inclusion. -/
theorem generic_fails : ¬ HornTest generic.{u} := by
  intro h
  let i := hornMap 0 0 0
  let S : Presentation.{u} i := (direct i).lift
  have e := horns.pull S.classification ((horns_iff _).mpr h)
  exact empty_outside_fails 0 0 0 ((horns_iff _).mp e)

theorem unrestricted_horns : HornTest (unique U.{u}) :=
  fun m n j => unrestricted (hornImage m n j)

theorem unrestricted_walls : RectangleTest (unique U.{u}) :=
  fun m n => unrestricted (wallImage m n)

theorem code_fibrancy (T : Tests) :
    HornTest (unique (Tests.codes.{u} T)) ↔
      ∀ m n j, Tests.ExtendsAll.{u} T (hornMap m n j) :=
  forall_congr' fun m => forall_congr' fun n => forall_congr' fun j =>
    T.codes_lift (hornImage m n j)

theorem code_wall (T : Tests) :
    RectangleTest (unique (Tests.codes.{u} T)) ↔
      ∀ m n, Tests.ExtendsAll.{u} T (boundaryMap m n) :=
  forall_congr' fun m => forall_congr' fun n => T.codes_lift (wallImage m n)

/-- The smaller generic display receives a name in the next level
whether or not the object of smaller codes is fibrant. -/
def Tests.raiseFamily (T : Tests) :
    Classification (Tests.family.{u} T) (Tests.family.{u+1} T) :=
  T.classify (Presentation.lift.{u,u+1} T.smallFamily) T.generic_pass

/-- Classifying the object of smaller codes as a *type* at the next
level is equivalent to extending small displays along the generators. -/
theorem internal_iff (T : Tests) :
    Nonempty (Classification (unique (Tests.codes.{u} T)) (Tests.family.{u+1} horns)) ↔
      ∀ m n j, Tests.ExtendsAll.{u} T (hornMap m n j) := by
  rw [horn_classifier, code_fibrancy]
  exact ⟨And.right,fun h => ⟨⟨direct _⟩,h⟩⟩

end RSTT.Simplicial.Families.Universe
