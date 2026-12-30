import InternalUniverse.Local

/-!
# Realignment over a decidable subobject

An extension of the displayed family along an inclusion only specifies
a pullback square. We can choose new small presentations of its fibers
so that the classifying code restricts *exactly* to the prescribed code.
The tag of every element also agrees on the subobject.
-/
namespace RSTT.Simplicial.Families.Universe
open Transfer Transfer.Double
universe u v w t
variable {A : Double.{v}} {B : Double.{w}} {E : Double.{t}} {m n : Nat}
  {p : Hom E B} {c : Hom A U.{u}}

/-- Decide pointwise image membership with an inverse on the image.
No compatibility between the decisions at different bidegrees is required. -/
structure Image (i : Hom A B) where
  find : ∀ {m n} (y : B.level m n), Option {x : A.level m n // i.app x = y}
  hit : ∀ {m n} (x : A.level m n), find (i.app x) = some ⟨x,rfl⟩

theorem Code.equal {F G : Code.{u} m n}
    (h : ∀ {k l} (z : (rectangle m n).level k l), F.slot z = G.slot z)
    (r : ∀ {i j k l} (a : Arrow i k) (b : Arrow j l) (z : (rectangle m n).level k l)
      (x : F.slot z) (y : G.slot z), HEq x y → HEq (F.res a b z x) (G.res a b z y)) :
    F = G := by
  have e : @F.slot = @G.slot := by funext k l z; exact h z
  cases F
  cases G
  cases e
  congr 1
  funext k l i j a b z x
  exact eq_of_heq (r a b z x x HEq.rfl)

namespace Align

/-- The data of a presentation at a single simplex. -/
structure Piece (p : Hom E B) (y : B.level m n) where
  slot : Type u
  read : slot → E.level m n
  over : ∀ x, p.app (read x) = y
  write : ∀ e, p.app e = y → slot
  read_write : ∀ e h, read (write e h) = e
  inj : ∀ x x', read x = read x' → x = x'

variable (F : Classification (Sec.drop generic c) p)
  (im : Image F.name) (S : Presentation.{u} p)

def given (x : A.level m n) : Piece.{u} p (F.name.app x) where
  slot := small.Slot (c.app x)
  read v := F.tag.app ⟨(x,small.read _ v),rfl⟩
  over v := Hom.at F.comm ⟨(x,small.read _ v),rfl⟩
  write e h :=
    let z := F.solve x e h
    small.write _ z.val.2 (z.property.trans (congrArg c.app (F.over x e h)))
  read_write e h := by
    refine Eq.trans (congrArg F.tag.app ?_) (F.tagged x e h)
    exact Subtype.ext (Prod.ext (F.over x e h).symm (small.read_write _ _ _))
  inj v v' h := small.inj (c.app x) (congrArg (fun z => z.val.2)
    (F.ext ⟨(x,small.read _ v),rfl⟩ ⟨(x,small.read _ v'),rfl⟩ rfl h))

def fallback (y : B.level m n) : Piece.{u} p y :=
  ⟨S.Slot y,S.read y,S.over y,S.write y,S.read_write y,fun _ _ => S.inj y⟩

def select (y : B.level m n) : Option {x : A.level m n // F.name.app x = y} → Piece.{u} p y
  | none => fallback S y
  | some ⟨x,h⟩ => h ▸ given F x

def realign : Presentation.{u} p where
  Slot y := (select F S y (im.find y)).slot
  read y := (select F S y (im.find y)).read
  over y := (select F S y (im.find y)).over
  write y := (select F S y (im.find y)).write
  read_write y := (select F S y (im.find y)).read_write
  inj := by intro m n y; exact (select F S y (im.find y)).inj _ _

theorem piece (x : A.level m n) :
    select F S (F.name.app x) (im.find (F.name.app x)) = given F x := by
  rw [im.hit]
  rfl

theorem slots (x : A.level m n) {y : B.level m n} {f : U.level m n}
    (e : F.name.app x = y) (h : c.app x = f) :
    (realign F im S).Slot y = small.Slot f := by
  cases e
  cases h
  exact congrArg Piece.slot (piece F im S x)

theorem values (x : A.level m n) {y : B.level m n} {f : U.level m n}
    (e : F.name.app x = y) (h : c.app x = f)
    (v : (realign F im S).Slot y) (w : small.Slot f) (r : HEq v w) :
    (realign F im S).read y v = F.tag.app ⟨(x,small.read f w),h.symm⟩ := by
  cases e
  cases h
  have agree {D D' : Piece.{u} p (F.name.app x)} (he : D = D')
      (z : D.slot) (z' : D'.slot) (hz : HEq z z') : D.read z = D'.read z' := by
    cases he
    cases eq_of_heq hz
    rfl
  exact agree (piece F im S x) v w r

theorem match_slot {X Y : Type u} (h : X = Y) (w : Y) : ∃ v : X, HEq v w := by
  cases h
  exact ⟨w,HEq.rfl⟩

theorem values_iff (x : A.level m n) {y : B.level m n} {f : U.level m n}
    (e : F.name.app x = y) (h : c.app x = f)
    (v : (realign F im S).Slot y) (w : small.Slot f) :
    HEq v w ↔ (realign F im S).read y v = F.tag.app ⟨(x,small.read f w),h.symm⟩ := by
  refine ⟨values F im S x e h v w,fun hr => ?_⟩
  obtain ⟨v',eq⟩ := match_slot (slots F im S x e h) w
  have hv := (realign F im S).inj y (hr.trans (values F im S x e h v' w eq).symm)
  exact hv.symm ▸ eq

/-- Equality on the whole chart, including the restriction maps. -/
theorem names : (realign F im S).classify.comp F.name = c := by
  apply Hom.ext
  intro m n x
  apply Code.equal
  · intro k l z
    exact slots F im S (A.pull z.1 z.2 x) (F.name.nat z.1 z.2 x) (c.nat z.1 z.2 x)
  · intro i j k l a b z v w he
    let z' := (rectangle m n).pull a b z
    have e := values F im S (A.pull z.1 z.2 x) (F.name.nat z.1 z.2 x)
      (c.nat z.1 z.2 x) v w he
    apply (values_iff F im S (A.pull z'.1 z'.2 x) (F.name.nat z'.1 z'.2 x)
      (c.nat z'.1 z'.2 x) _ _).mpr
    refine Eq.trans ((realign F im S).read_write _ _ _) ?_
    refine Eq.trans (congrArg (E.pull a b) e) ?_
    refine Eq.trans (F.tag.nat a b _).symm ?_
    apply congrArg F.tag.app
    exact Subtype.ext (Prod.ext (A.comp z.1 z.2 a b x) rfl)

theorem read_congr {f g : U.{u}.level m n} (e : f = g)
    (v : small.Slot f) (w : small.Slot g) (r : HEq v w) : small.read f v = small.read g w := by
  cases e
  cases eq_of_heq r
  rfl

/-- Realignment also preserves the specified pullback square on elements. -/
theorem tags : (realign F im S).tag.comp F.tag = (Sec.var generic c).map := by
  apply Hom.ext
  intro m n z
  let x := z.val.1
  let w := small.write _ z.val.2 z.property
  have ey : F.name.app x = (Presentation.chart (F.name.app x)).app (top m n) := (B.id _).symm
  obtain ⟨v,r⟩ := match_slot (slots F im S x ey rfl) w
  have h : (realign F im S).read _ v = F.tag.app z := by
    refine Eq.trans (values F im S x ey rfl v w r) (congrArg F.tag.app ?_)
    exact Subtype.ext (Prod.ext rfl (small.read_write _ _ _))
  refine Eq.trans (congrArg (realign F im S).tag.app h.symm) ?_
  refine Eq.trans ((realign F im S).tag_read (F.name.app x) v) ?_
  exact (read_congr (Hom.at (names F im S) x) v w r).trans (small.read_write _ _ _)

end Align
end RSTT.Simplicial.Families.Universe
