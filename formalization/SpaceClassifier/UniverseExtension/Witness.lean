import UniverseExtension.Morphisms

/-! From internal witnesses to extending maps of universes. -/
open CategoryTheory
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.UniverseExtension.Maps
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe
universe u v
variable {D : Double.{u+1}} (j : Hom D Object.{u})

/-- The two geometric facts about the chosen predicate of equivalence.
A witness implies weak equivalence. A weak equivalence gives a display
of witnesses that is a trivial fibration over the parameter space. -/
structure Detects : Prop where
  sound : ∀ ⦃X : Double.{u+1}⦄ (t : Hom X Object.{u}),
    Nonempty (Sec j t) → Weak (total (read t))
  contractible : ∀ ⦃X : Double.{u+1}⦄ (t : Hom X Object.{u}),
    Weak (total (read t)) → Split.Triv (Sec.drop j t)

def larger (A : Double.{u}) : Double.{u+1} where
  level m n := ULift.{u+1} (A.level m n)
  pull a b x := ⟨A.pull a b x.down⟩
  id x := congrArg ULift.up (A.id x.down)
  comp a b c d x := congrArg ULift.up (A.comp a b c d x.down)

def upward (A : Double.{u}) : Double.Equiv A (larger A) where
  hom := ⟨fun x => ⟨x⟩,fun _ _ _ => rfl⟩
  inv := ⟨fun x => x.down,fun _ _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

variable {A B : Double.{u}} {Y Z : Double.{v}}

def raiseDrop (p : Hom Y Z) (a : Hom A Z) :
    Comparison (Sec.drop p a) (Sec.drop p (a.comp (upward A).inv)) :=
  ⟨⟨Split.lift p (a.comp (upward A).inv) (upward A).hom,Split.lift p a (upward A).inv,fun _ => rfl,fun _ => rfl⟩,
    upward _,fun _ => rfl⟩

def action_large (t : Hom A Object.{u}) :
    Comparison (action (read t)) (total (read (t.comp (upward A).inv))) :=
  (action_square _).trans
    ⟨(raiseDrop family (source.comp t)).source,
      (raiseDrop family (target.comp t)).source,fun _ => rfl⟩

theorem sound_small (h : Detects j) (t : Hom A Object.{u}) (s : Sec j t) :
    Weak (action (read t)) :=
  (weak_size.{u,u+1} (action_large t)).mpr (h.sound _ ⟨s.pull (upward A).inv⟩)

theorem trivial_small (h : Detects j) (t : Hom A Object.{u}) (w : Weak (action (read t))) :
    RectangleTest (Sec.drop j t) := by
  have W := (weak_size.{u,u+1} (action_large t)).mp w
  have T := (rectangleTest _).mpr (h.contractible _ W)
  exact fun m n => ((raiseDrop j t).lifts _).mpr (T m n)

/-- Witness extension for a prescribed weak equivalence.
Specialization of Shulman Lemma 2.1 to generator lifting problems. -/
theorem witness_extension (h : Detects j) {m n : ℕ} {i : Hom A B}
    (e : Comparison (boundaryMap m n) i) (t : Hom B Object.{u}) (w : Weak (action (read t)))
    (a : Hom A D) (ha : j.comp a = t.comp i) :
    ∃ b : Hom B D, b.comp i = a ∧ j.comp b = t := by
  have L := changeSource e _ (trivial_small j h t w m n)
  let g : Hom A (Sec.context j t) := Sec.extend i ⟨a,ha⟩
  obtain ⟨l,he,hb⟩ := L g (.id _) rfl
  exact ⟨(Sec.var j t).map.comp l,congrArg (fun x => (Sec.var j t).map.comp x) he,
    (congrArg (fun x => Hom.comp x l) (Sec.var j t).lies).trans
      (congrArg (fun x => t.comp x) hb)⟩

/-- The projection sending a classified equivalence to its target is
a trivial Reedy fibration. -/
theorem target_trivial (h : Detects j) : Split.Triv (target.comp j) := by
  apply (rectangleTest _).mp
  intro m n
  let i := grow.{u} (boundaryMap m n)
  have : Mono (Reedy.map i) := mono_wall m n
  let e := growComparison.{u} (boundaryMap m n)
  apply changeSource e.symm
  intro a b ha
  obtain ⟨t,ht,hb,w⟩ := extend_map i (Decode.raiseImage (wallImage m n)) (j.comp a) b ha.symm
    (sound_small j h _ ⟨a,rfl⟩)
  obtain ⟨l,hl,hl'⟩ := witness_extension j h e t w a ht.symm
  exact ⟨l,hl,(congrArg (fun x => target.comp x) hl').trans hb⟩

end RSTT.Simplicial.UniverseExtension.Maps
