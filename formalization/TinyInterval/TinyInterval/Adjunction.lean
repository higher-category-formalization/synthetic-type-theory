import TinyInterval.Cubes

/-! The external right adjoint of power by the interval. -/

universe u v w

namespace TinyInterval

open Cell

variable {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}}

/-- The Yoneda embedding of a cell. -/
abbrev represent (Q : Cell) : Space.{0} where
  obj P := Hom P Q
  res f g := f ≫ g
  res_id _ := rfl
  res_comp _ _ _ := rfl

def representMap {P Q : Cell} (a : Hom P Q) : Map (represent P) (represent Q) where
  app _ b := b ≫ a
  natural _ _ := rfl

def element {P : Cell} (x : X.obj P) : Map (represent P) X where
  app _ f := X.res f x
  natural a b := (X.res_comp a b x).symm

theorem element_natural {P Q : Cell} (a : Hom P Q) (x : X.obj Q) :
    element (X.res a x) = (element x).comp (representMap a) := by
  apply Map.ext
  intro R b
  exact X.res_comp b a x

theorem element_post (f : Map X Y) {P : Cell} (x : X.obj P) :
    element (f.app P x) = f.comp (element x) := by
  apply Map.ext
  intro R b
  exact (f.natural b x).symm

/-- The right adjoint evaluated by testing maps out of the powered
representable. Small representables keep the value universe unchanged. -/
abbrev right (Y : Space.{v}) : Space.{v} where
  obj P := Map (power (represent P)) Y
  res a g := g.comp (powerMap (representMap a))
  res_id _ := rfl
  res_comp _ _ _ := rfl

def rightMap (f : Map X Y) : Map (right X) (right Y) where
  app _ g := f.comp g
  natural _ _ := rfl

/-- Transpose a map out of an interval power. -/
def mate (f : Map (power X) Y) : Map X (right Y) where
  app _ x := f.comp (powerMap (element x))
  natural a x := by rw [element_natural]; rfl

/-- Evaluate a transposed map at a cell, using the generic element
of the extended cell. -/
def unmate (g : Map X (right Y)) : Map (power X) Y where
  app P x := (g.app P.next x).app P (ident P.next)
  natural {P Q} a x := by
    change (g.app P.next (X.res (lift a) x)).app P (ident P.next) = _
    rw [g.natural]
    exact (g.app Q.next x).natural a (ident Q.next)

theorem unmate_mate (f : Map (power X) Y) : unmate (mate f) = f := by
  apply Map.ext
  intro P x
  change f.app P (X.res (ident P.next) x) = _
  rw [X.res_id]

theorem mate_unmate (g : Map X (right Y)) : mate (unmate g) = g := by
  apply Map.ext
  intro P x
  apply Map.ext
  intro Q a
  change (g.app Q.next (X.res a x)).app Q (ident Q.next) = _
  rw [g.natural]
  rfl

theorem mate_natural_left (h : Map X Y) (f : Map (power Y) Z) :
    mate (f.comp (powerMap h)) = (mate f).comp h := by
  apply Map.ext
  intro P x
  change _ = f.comp (powerMap (element (h.app P x)))
  rw [element_post]
  rfl

theorem mate_natural_right (f : Map (power X) Y) (h : Map Y Z) :
    mate (h.comp f) = (rightMap h).comp (mate f) := rfl

/-- The external counit of the tiny interval adjunction. -/
def counit (Y : Space.{v}) : Map (power (right Y)) Y :=
  unmate (Map.ident _)

theorem counit_factor (f : Map (power X) Y) :
    (counit Y).comp (powerMap (mate f)) = f := unmate_mate f

theorem counit_unique (f : Map (power X) Y) (g : Map X (right Y)) :
    (counit Y).comp (powerMap g) = f ↔ g = mate f := by
  constructor
  · intro h
    rw [← h]
    exact (mate_unmate g).symm
  · intro h
    rw [h, counit_factor]

/-- The interval presheaf is represented by the one-cube at degree zero. -/
abbrev interval : Space.{0} where
  obj P := Coord P
  res a i := i.pull a
  res_id _ := rfl
  res_comp _ _ _ := rfl

def toInterval : Map (represent ⟨1, 0⟩) interval where
  app _ f := (axis ⟨0, 0⟩).pull f
  natural _ _ := rfl

def fromInterval : Map interval (represent ⟨1, 0⟩) where
  app _ i := ⟨fun x => ((), i.val x), fun _ => 0, fun h => ⟨trivial, i.mono h⟩,
    fun _ => Nat.le_refl _⟩
  natural _ _ := rfl

theorem to_from : toInterval.comp fromInterval = Map.ident interval := rfl

theorem from_to : fromInterval.comp toInterval = Map.ident (represent ⟨1, 0⟩) := by
  apply Map.ext
  intro P f
  apply Hom.ext
  · intro x
    rfl
  · intro i
    apply Fin.ext
    exact (Nat.lt_one_iff.mp (f.simplex i).isLt).symm

/-- Degeneracies in the simplicial direction stay untouched by powering. -/
theorem power_res {P Q : Cell} (a : Hom P Q) (x : (power X).obj Q) :
    (power X).res a x = X.res (lift a) x := rfl

end TinyInterval
