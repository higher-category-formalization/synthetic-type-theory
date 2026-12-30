import ModalFin.Naive

/-!
# A conditional comparison at set-valued codes

The data extracted from a candidate universe are its ordinary category
on set-valued codes, the covariant decoding and its action on arrows.
Directed univalence for these codes says precisely that this action
is invertible. No classifier for higher spaces is presumed in Lean.
-/
namespace ModalFin
universe u v w

/-- A set-valued covariant family. -/
structure Family (C : Cat.{u,v}) where
  el : C.Obj → Type w
  act : {x y : C.Obj} → C.Hom x y → el x → el y
  unit : ∀ x a, act (C.one x) a = a
  comp : ∀ {x y z} (f : C.Hom x y) (g : C.Hom y z) a,
    act (C.seq f g) a = act g (act f a)

def FiniteSet (A : Type w) : Prop := ∃ n, Nonempty (Iso (Fin n) A)

theorem FiniteSet.congr {A : Type u} {B : Type v} (h : FiniteSet A) (e : Iso A B) :
    FiniteSet B := by
  obtain ⟨n, ⟨f⟩⟩ := h
  exact ⟨n, ⟨f.thenIso e⟩⟩

namespace Family
variable {C : Cat.{u,v}} (F : Family.{u,v,w} C)

/-- Small fibers are sets. A chosen inverse to the actual transport map
is the hom part of directed univalence in this fragment. -/
structure Directed : Type (max u v w) where
  code : {x y : C.Obj} → (F.el x → F.el y) → C.Hom x y
  left : ∀ {x y} (f : C.Hom x y), code (F.act f) = f
  right : ∀ {x y} (g : F.el x → F.el y), F.act (code g) = g

def OnObj (x : C.Obj) := FiniteSet (F.el x)

def pointing := (x : C.Obj) × F.el x

def pointed : Cat.{max u w, v} where
  Obj := F.pointing
  Hom x y := {f : C.Hom x.1 y.1 // F.act f x.2 = y.2}
  one x := ⟨_, F.unit x.1 x.2⟩
  seq f g := ⟨_, by rw [F.comp f.val g.val, f.property, g.property]⟩
  left _ := Subtype.ext (C.left _)
  right _ := Subtype.ext (C.right _)
  assoc _ _ _ := Subtype.ext (C.assoc _ _ _)

def finitePointed (x : F.pointed.Obj) := F.OnObj x.1

abbrev finStar := F.pointed.restrict F.finitePointed

/-- For a family valued in sets, transport along any isomorphism is
an invertible function. -/
def transportIso {x y : C.Obj} (f : C.Hom x y) (h : Cat.Inverse (C := C) f) :
    Iso (F.el x) (F.el y) where
  toFun := F.act f
  invFun := F.act h.back
  left a := by rw [← F.comp, h.left, F.unit]
  right a := by rw [← F.comp, h.right, F.unit]

theorem finiteInvariant : Cat.Invariant (C := F.pointed) F.finitePointed := by
  intro x y f inv hx
  have h : Cat.Inverse (C := C) f.val :=
    ⟨inv.back.val, congrArg Subtype.val inv.left, congrArg Subtype.val inv.right⟩
  exact FiniteSet.congr hx (F.transportIso f.val h)

abbrev fiber (A : F.finStar.Obj) := F.el A.val.1

def value (A : F.finStar.Obj) : F.fiber A := A.val.2

abbrev Based (A B : F.finStar.Obj) :=
  {g : F.fiber A → F.fiber B // g (F.value A) = F.value B}

def read {A B : F.finStar.Obj} (f : F.finStar.Hom A B) : F.Based A B :=
  ⟨F.act f.val, f.property⟩

theorem read_unit (A : F.finStar.Obj) :
    (F.read (A := A) (B := A) (F.finStar.one A)).val = id :=
  funext (F.unit A.val.1)

theorem read_seq {A B D : F.finStar.Obj} (f : F.finStar.Hom A B)
    (g : F.finStar.Hom B D) :
    (F.read (A := A) (B := D) (F.finStar.seq f g)).val =
      (F.read (A := B) (B := D) g).val ∘ (F.read (A := A) (B := B) f).val :=
  funext (F.comp f.val g.val)

/-- The forward map remembers exactly the basepoint-preserving function. -/
def hom (d : F.Directed) (A B : F.finStar.Obj) :
    Iso (F.finStar.Hom A B) (F.Based A B) where
  toFun := F.read (A := A) (B := B)
  invFun f := ⟨d.code f.val, by rw [d.right]; exact f.property⟩
  left _ := Subtype.ext (d.left _)
  right _ := Subtype.ext (d.right _)

/-- An independent condition on which finite sets are represented. -/
def CoversFinite := ∀ A : Type w, FiniteSet A → ∃ x, Nonempty (Iso (F.el x) A)

theorem covers_points (cover : F.CoversFinite) {A : Type w} (a : A) (h : FiniteSet A) :
    ∃ x : F.finStar.Obj, ∃ e : Iso (F.fiber x) A, e.toFun (F.value x) = a := by
  obtain ⟨x, ⟨e⟩⟩ := cover A h
  exact ⟨⟨⟨x, e.invFun a⟩, h.congr e.symm⟩, e, e.right a⟩

/-- Maps at every bidegree, including the action of vertical isomorphisms. -/
def objectCut := (F.pointed.selected F.finitePointed).cut

def readGrid : Ctx.Sub F.objectCut F.finStar.nerve :=
  Cat.restrictGrid (C := F.pointed) F.finitePointed

def writeGrid : Ctx.Sub F.finStar.nerve F.objectCut :=
  Cat.includeGrid (C := F.pointed) F.finitePointed

theorem cut_roundtrip : F.readGrid.thenSub F.writeGrid = F.objectCut.identity := rfl
theorem nerve_roundtrip : F.writeGrid.thenSub F.readGrid = F.finStar.nerve.identity := rfl

end Family

/-- An actual test model for the set-level hypotheses. -/
def Sets : Cat.{u+1,u} where
  Obj := Type u
  Hom A B := A → B
  one _ := id
  seq f g := g ∘ f
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl

abbrev decode : Family.{u+1,u,u} Sets where
  el A := A
  act f := f
  unit _ _ := rfl
  comp _ _ _ := rfl

def decodeDirected : decode.{u}.Directed :=
  ⟨fun f => f, fun _ => rfl, fun _ => rfl⟩

theorem decodeCovers : decode.{u}.CoversFinite := fun A _ => ⟨A, ⟨Iso.refl _⟩⟩

end ModalFin
