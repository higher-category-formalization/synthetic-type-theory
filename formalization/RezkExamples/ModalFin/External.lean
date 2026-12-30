import ModalFin.Classifier

/-!
# Transfer of the set-level construction

The external category uses all finite pointed sets in the fiber universe.
The category of codes may live at an unrelated level.
-/
namespace ModalFin
open Stage
universe u v w

namespace Family
variable {C : Cat.{u,v}} (F : Family.{u,v,w} C)

/-- The target object remembers the actual extra point. -/
def external (x : F.finStar.Obj) : decode.{w}.finStar.Obj :=
  ⟨⟨F.fiber x, F.value x⟩, x.property⟩

def fullFaithful (d : F.Directed) (A B : F.finStar.Obj) :
    Iso (F.finStar.Hom A B) (decode.finStar.Hom (F.external A) (F.external B)) :=
  F.hom d A B

theorem essentiallySurjective (cover : F.CoversFinite) (A : decode.{w}.finStar.Obj) :
    ∃ x, ∃ f : decode.finStar.Hom (F.external x) A,
      Nonempty (Cat.Inverse (C := decode.finStar) f) := by
  obtain ⟨x, e, he⟩ := F.covers_points cover A.val.2 A.property
  let inv : decode.finStar.Hom A (F.external x) :=
    ⟨e.invFun, show e.invFun A.val.2 = F.value x from (congrArg e.invFun he.symm).trans (e.left _)⟩
  exact ⟨x, ⟨e.toFun, he⟩,
    ⟨⟨inv, Subtype.ext (funext e.left), Subtype.ext (funext e.right)⟩⟩⟩

/-- Evaluation on code diagrams is functorial even without
surjectivity or injectivity of the action on arrows. -/
def project : Ctx.Sub F.finStar.nerve decode.{w}.finStar.nerve where
  app _ D :=
    { obj := fun a => F.external (D.obj a)
      map := fun a b h => F.read (A := D.obj a) (B := D.obj b) (D.map a b h)
      unit := fun a => by
        rw [D.unit]
        exact Subtype.ext (F.read_unit _)
      mul := fun a b c p q => by
        rw [← D.mul a b c p q]
        exact Subtype.ext (F.read_seq (A := D.obj a) (B := D.obj b) (D := D.obj c) _ _).symm }
  natural _ _ := rfl

/-- A lift of an external diagram with specified codes above its objects.
The vertical action uses the same inverse as the horizontal action. -/
def liftGrid {i : Stage} (d : F.Directed) (o : Index i → F.finStar.Obj)
    (g : ∀ a b : Index i, a.1 ≤ b.1 → F.Based (o a) (o b))
    (unit : ∀ a, (g a a (Fin.le_refl _)).val = id)
    (mul : ∀ a b c p q, (g a c (Fin.le_trans p q)).val =
      (g b c q).val ∘ (g a b p).val) : F.finStar.Grid i where
  obj := o
  map a b p := (F.hom d (o a) (o b)).invFun (g a b p)
  unit a := by
    let e := F.hom d (o a) (o a)
    apply Eq.trans _ (e.left (F.finStar.one (o a)))
    exact congrArg e.invFun (Subtype.ext ((unit a).trans (F.read_unit (o a)).symm))
  mul a b c p q := by
    let f := (F.hom d (o a) (o b)).invFun (g a b p)
    let k := (F.hom d (o b) (o c)).invFun (g b c q)
    let e := F.hom d (o a) (o c)
    refine Eq.trans (e.left (F.finStar.seq f k)).symm (congrArg e.invFun (Subtype.ext ?_))
    have r : (F.read (A := o a) (B := o b) f).val = (g a b p).val :=
      congrArg Subtype.val ((F.hom d _ _).right _)
    have s : (F.read (A := o b) (B := o c) k).val = (g b c q).val :=
      congrArg Subtype.val ((F.hom d _ _).right _)
    refine (F.read_seq (A := o a) (B := o b) (D := o c) f k).trans ?_
    rw [s, r, mul _ b _ p q]

theorem liftGrid_map {i : Stage} (d : F.Directed) (o : Index i → F.finStar.Obj)
    (g : ∀ a b : Index i, a.1 ≤ b.1 → F.Based (o a) (o b))
    (unit : ∀ a, (g a a (Fin.le_refl _)).val = id)
    (mul : ∀ a b c p q, (g a c (Fin.le_trans p q)).val =
      (g b c q).val ∘ (g a b p).val)
    (a b : Index i) (p : a.1 ≤ b.1) :
    (F.project.app i (F.liftGrid d o g unit mul)).map a b p = g a b p :=
  (F.hom d _ _).right _

/-- For the concrete interpretation the comparison is a literal inverse
at the level of diagrams, including the placement of the points. -/
theorem concrete :
    decode.{w}.readGrid.thenSub decode.project = decode.readGrid := rfl

end Family
end ModalFin
