import ModalFin.Classifier

/-!
# Pointing a whole diagram

In the set-valued comparison, giving compatible points is the same as
giving a point on the initial horizontal face. This calculation includes
the transport induced by a restriction which changes the initial vertex.
-/
namespace ModalFin.Family
open Stage
universe u v w
variable {C : Cat.{u,v}} (F : Family.{u,v,w} C) {i j k : Stage}

structure Points (D : C.Grid i) where
  value : ∀ a, F.el (D.obj a)
  along : ∀ a b p, F.act (D.map a b p) (value a) = value b

namespace Points
variable {F} {D : C.Grid i}

theorem ext {s t : F.Points D} (p : ∀ a, s.value a = t.value a) : s = t := by
  have h := funext p
  cases s; cases t; cases h
  rfl

def pull (s : F.Points D) (a : Arr j i) : F.Points (D.pull a) where
  value b := s.value (a.index b)
  along _ _ _ := s.along _ _ _

theorem pull_comp (s : F.Points D) (a : Arr j i) (b : Arr k j) :
    (s.pull a).pull b = s.pull (b.comp a) := rfl

/-- The category of pointed objects has the expected diagrams. -/
def total (s : F.Points D) : F.pointed.Grid i where
  obj a := ⟨D.obj a, s.value a⟩
  map a b p := ⟨D.map a b p, s.along a b p⟩
  unit a := Subtype.ext (D.unit a)
  mul a b c p q := Subtype.ext (D.mul a b c p q)

theorem total_pull (s : F.Points D) (a : Arr j i) :
    (s.pull a).total = s.total.pull a := rfl

theorem total_cut (s : F.Points D) :
    (F.pointed.selected F.finitePointed).holds _ s.total ↔
      (C.selected F.OnObj).holds _ D := Iff.rfl

def fromStart (x : F.el (D.obj (0,0))) : F.Points D where
  value a := F.act (D.map (0,0) a (Fin.zero_le _)) x
  along a b p := by rw [← F.comp, D.mul]

theorem fromStart_value (x : F.el (D.obj (0,0))) :
    (fromStart (D := D) (F := F) x).value (0,0) = x := by
  change F.act (D.map _ _ _) x = x
  rw [D.unit, F.unit]

theorem fromStart_pull (x : F.el (D.obj (0,0))) (a : Arr j i) :
    (fromStart (D := D) (F := F) x).pull a =
    fromStart (D := D.pull a) (F := F) (F.act (D.map (0,0) (a.index (0,0)) (Fin.zero_le _)) x) :=
  ext fun b => by
    change F.act (D.map (0,0) (a.index b) _) x =
      F.act (D.map (a.index (0,0)) (a.index b) _) (F.act (D.map _ _ _) x)
    erw [← F.comp, D.mul]

/-- Given points on the initial vertical column, there exists a unique
extension to the full diagram. The extension at (r,v) only uses the
horizontal arrow in row v. -/
def extend (s : F.Points (D.pull (vertex i 0))) : F.Points D where
  value a := F.act (D.map (0,a.2) a (Fin.zero_le _)) (s.value (0,a.2))
  along a b p := by
    have q : F.act (D.map (0,a.2) (0,b.2) (Fin.le_refl _)) (s.value (0,a.2)) = s.value (0,b.2) :=
      s.along (0,a.2) (0,b.2) (Fin.le_refl _)
    erw [← q, ← F.comp, ← F.comp, D.mul, D.mul]

def initial (F : Family.{u,v,w} C) (D : C.Grid i) :
    Iso (F.Points D) (F.Points (D.pull (vertex i 0))) where
  toFun s := s.pull (vertex i 0)
  invFun s := extend s
  left s := ext fun a => s.along (0,a.2) a (Fin.zero_le _)
  right s := ext fun a => by
    obtain ⟨r,v⟩ := a
    have hr : r = 0 := by
      change Fin 1 at r
      exact (Fin.zero_eq_mk.mpr (by omega)).symm
    subst r
    change F.act (D.map (0,v) (0,v) _) (s.value (0,v)) = _
    erw [D.unit, F.unit]

/-- For a single base arrow the lift computes its target by the
transport map that enters the directed-univalence hypothesis. -/
theorem endpoint (F : Family.{u,v,w} C) {x y : C.Obj} (f : C.Hom x y) (a : F.el x) :
    (fromStart (F := F) (D := Cat.Grid.edge (C := C) x y f) a).value (1,0) = F.act f a := rfl

end Points

def forgetPoints (D : F.pointed.Grid i) : C.Grid i where
  obj a := (D.obj a).1
  map a b p := (D.map a b p).val
  unit a := congrArg Subtype.val (D.unit a)
  mul a b c p q := congrArg Subtype.val (D.mul a b c p q)

def readPoints (D : F.pointed.Grid i) : F.Points (F.forgetPoints D) where
  value a := (D.obj a).2
  along a b p := (D.map a b p).property

def pointsIso (i : Stage) :
    Iso (F.pointed.Grid i) ((D : C.Grid i) × F.Points D) where
  toFun e := ⟨F.forgetPoints e, F.readPoints e⟩
  invFun e := e.snd.total
  left _ := rfl
  right _ := rfl

end ModalFin.Family
