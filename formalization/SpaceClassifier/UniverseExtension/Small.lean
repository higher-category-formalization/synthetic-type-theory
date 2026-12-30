import InternalUniverse.Fibrancy

/-! Change the size of the test map and shrink a display over its domain.
All changes of size in this module are explicit isomorphisms of diagrams. -/
namespace RSTT.Simplicial.UniverseExtension
open Transfer Transfer.Double Families Families.Universe
universe u v

def raise (X : Double.{0}) : Double.{u} where
  level m n := ULift.{u} (X.level m n)
  pull a b z := ⟨X.pull a b z.down⟩
  id z := congrArg ULift.up (X.id z.down)
  comp a b c d z := congrArg ULift.up (X.comp a b c d z.down)

def up (X : Double.{0}) : Double.Equiv X (raise.{u} X) where
  hom := ⟨ULift.up, fun _ _ _ => rfl⟩
  inv := ⟨ULift.down, fun _ _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

variable {A B : Double.{0}} {P : Double.{v}} {Q : Double.{u}}

def grow (i : Hom A B) : Hom (raise.{u} A) (raise.{u} B) :=
  (up B).hom.comp (i.comp (up A).inv)

def growComparison (i : Hom A B) : Comparison i (grow.{u} i) :=
  ⟨up _,up _,fun _ => rfl⟩

/-- A presentation of a display over a small test domain presents the
whole total space in the fiber level. Its restriction maps are transported
via the presentation, so no natural choice of slots is required. -/
def reduce (T : Presentation.{u} (unique P)) : Double.{u} where
  level m n := T.Slot (m := m) (n := n) ()
  pull a b z := T.write () (P.pull a b (T.read () z)) rfl
  id z := by apply T.inj (); erw [T.read_write, P.id]
  comp a b c d z := by apply T.inj (); erw [T.read_write,T.read_write,T.read_write,P.comp]

def reduceIso (T : Presentation.{u} (unique P)) : Double.Equiv P (reduce T) where
  hom := ⟨fun z => T.write () z rfl, by
    intro m n k l a b z
    change T.write () _ _ = T.write () (P.pull a b (T.read () (T.write () z rfl))) _
    erw [T.read_write]⟩
  inv := ⟨fun z => T.read () z,fun _ _ _ => T.read_write _ _ _⟩
  left z := T.read_write _ _ _
  right z := T.inj () (T.read_write _ _ _)

def display (p : Hom P A) (e : Double.Equiv P Q) : Hom Q (raise.{u} A) :=
  (up A).hom.comp (p.comp e.inv)

def displayComparison (p : Hom P A) (e : Double.Equiv P Q) :
    Comparison p (display p e) :=
  ⟨e, up _, fun z => congrArg ((up A).hom.comp p).app (e.left z).symm⟩

def lower (q : Hom Q (raise.{u} B)) : Hom Q B := (up B).inv.comp q

def lowerComparison (q : Hom Q (raise.{u} B)) : Comparison q (lower q) :=
  ⟨⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩,
    ⟨(up B).inv,(up B).hom,fun _ => rfl,fun _ => rfl⟩,fun _ => rfl⟩

/-- Descend a pullback produced after shrinking back to the original family. -/
def descend {i : Hom A B} {p : Hom P A} {e : Double.Equiv P Q}
    {D : Double.{u}} {q : Hom D (raise.{u} B)}
    (F : Classification (display p e) q) (he : F.name = grow i) :
    Classification p (lower q) where
  name := i
  tag := F.tag.comp e.hom
  comm := by
    apply Hom.ext
    intro m n x
    have t := Hom.at F.comm (e.hom.app x)
    rw [he] at t
    change q.app _ = ULift.up (i.app (p.app (e.inv.app (e.hom.app x)))) at t
    rw [e.left] at t
    exact congrArg ULift.down t
  solve y z h := e.inv.app (F.solve ((up A).hom.app y) z (by rw [he]; exact ULift.ext h))
  over _ _ _ := congrArg ULift.down (F.over _ _ _)
  tagged _ _ _ := (congrArg F.tag.app (e.right _)).trans (F.tagged _ _ _)
  ext := by
    intro m n x y h k
    have t : (display p e).app (e.hom.app x) = (display p e).app (e.hom.app y) := by
      change ULift.up (p.app (e.inv.app (e.hom.app x))) = ULift.up (p.app (e.inv.app (e.hom.app y)))
      rw [e.left,e.left,h]
    exact (e.left x).symm.trans ((congrArg e.inv.app (F.ext _ _ t k)).trans (e.left y))

/-- The geometric work required of the model in the fiber universe. -/
def CanExtend (T : Tests) (i : Hom A B) : Prop :=
  ∀ {X : Double.{u}} (a : Hom X (raise.{u} A)), T.Pass a →
    ∃ (D : Double.{u}) (q : Hom D (raise.{u} B)), T.Pass q ∧
      ∃ F : Classification a q, F.name = grow i

/-- An extension into the test level suffices at every ambient level.
This is the only resizing step used in the fibrancy proof. -/
theorem shrink_extend {T : Tests} {i : Hom A B} (h : CanExtend.{u} T i)
    (p : Hom P A) (S : Presentation.{u} p) (hp : T.Pass p) :
    ∃ (D : Double.{u}) (q : Hom D B), T.Pass q ∧ ∃ F : Classification p q, F.name = i := by
  let R : Presentation.{u} (unique P) := S.compose (direct (unique A))
  let e := reduceIso R
  obtain ⟨D,q,hq,F,he⟩ := h (display p e) (fun j =>
    ((displayComparison p e).lifts _).mp (hp j))
  exact ⟨D,lower q,(fun j => ((lowerComparison q).lifts _).mp (hq j)),descend F he,rfl⟩

/-- Realign the extension to recover the prescribed classifying map
on the test domain exactly. -/
theorem lift_codes {T : Tests} {i : Hom A B} (im : Image i) (h : CanExtend.{u} T i) :
    Lifts i (unique (Tests.codes.{u} T)) := by
  intro a g _
  let c := T.inclusion.comp a
  let G := (pullback generic c).factor T.inclusion a rfl
  obtain ⟨D,q,hq,F,e⟩ := shrink_extend h (Sec.drop generic c)
    (G.present T.smallFamily) (T.pull G T.generic_pass)
  let l : Image F.name := e.symm ▸ im
  let R := Align.realign F l (direct q)
  refine ⟨(T.classify R hq).name,?_,terminal _ _⟩
  rw [← e]
  exact Hom.ext fun x => Subtype.ext (Hom.at (Align.names F l (direct q)) x)

end RSTT.Simplicial.UniverseExtension
