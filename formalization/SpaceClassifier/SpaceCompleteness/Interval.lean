import SpaceCompleteness.Transport

/-! The coherent interval has two opposite paths between any generalized points.
The composites have constant long edge, strictly. -/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Completeness
open Transfer Transfer.Double Families Families.Universe
open Transfer.Reedy hiding decode
open Split hiding proj
open UniverseExtension Families.Covariant Transfer.Geometric Inverse Triangle Triangle.Based
universe u v w
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096


def J : Space where
  level n := Fin (n+1) → Bool
  pull a x i := x (a i)
  id _ := rfl
  comp _ _ _ := rfl

def originMap : Transfer.Map (standard 0) J := ⟨fun _ _ => false,fun _ _ => rfl⟩
def dropJ : Transfer.Map J (standard 0) := ⟨fun _ => constAt 0,fun _ _ => rfl⟩

abbrev D := Double.power (horiz J) Spaces.{u}
abbrev P := prod D.{u} (horiz J)
abbrev Point := Hom P.{u} (horiz J)

def cut (a b : Bool) (k : Fin 2) := if k = 0 then a else b
def mid (a b : Bool) (t s : Fin 2) := if t = s then a else b

def edgeJ (x y : Point.{u}) : Hom (prod P.{u} intervalObject) (horiz J) where
  app z i := cut (x.app z.1 i) (y.app z.1 i) ((show Transfer.Arrow _ 1 from z.2) i)
  nat a b z := by
    change (fun i => cut (x.app (P.pull a b z.1) i) (y.app (P.pull a b z.1) i) _) = _
    rw [x.nat, y.nat]
    rfl

def faceJ (x y : Point.{u}) : Hom (prod P.{u} Full) (horiz J) where
  app z i := mid (x.app z.1 i) (y.app z.1 i) (z.2.t i) (z.2.u i)
  nat a b z := by
    change (fun i => mid (x.app (P.pull a b z.1) i) (y.app (P.pull a b z.1) i) _ _) = _
    rw [x.nat, y.nat]
    rfl

def ev := uncurry (.id D.{u})
def atPoint (x : Point.{u}) := ev.comp (pair (fst _ _) x)
def step (x y : Point.{u}) := curry (ev.comp (pair ((fst _ _).comp (fst _ _)) (edgeJ x y)))
def across (x y : Point.{u}) := curry (ev.comp (pair ((fst _ _).comp (fst _ _)) (faceJ x y)))
def fixed (x : Point.{u}) := curry ((atPoint x).comp (fst _ intervalObject))

theorem start (x y : Point.{u}) : Action.start.comp (step x y) = atPoint x := rfl
theorem finish (x y : Point.{u}) : Action.finish.comp (step x y) = atPoint y := rfl

theorem first (x y : Point.{u}) : short₁ (across x y) = step x y := by
  have e : (faceJ x y).comp (base P (bot false)) = edgeJ x y := by
    apply Hom.ext
    intro k l z
    funext i
    exact (show ∀ (a b : Bool) (t : Fin 2), mid a b t 0 = cut a b t by decide)
      (x.app z.1 i) (y.app z.1 i) ((show Transfer.Arrow _ 1 from z.2) i)
  exact congrArg (fun d => curry (ev.comp (pair ((fst _ _).comp (fst P intervalObject)) d))) e

theorem second (x y : Point.{u}) : short₂ (across x y) = step y x := by
  have e : (faceJ x y).comp (base P (side false)) = edgeJ y x := by
    apply Hom.ext
    intro k l z
    funext i
    exact (show ∀ (a b : Bool) (t : Fin 2), mid a b 1 t = cut b a t by decide)
      (x.app z.1 i) (y.app z.1 i) ((show Transfer.Arrow _ 1 from z.2) i)
  exact congrArg (fun d => curry (ev.comp (pair ((fst _ _).comp (fst P intervalObject)) d))) e

theorem outer (x y : Point.{u}) : chord (across x y) = fixed x := by
  have e : (faceJ x y).comp (base P (diag)) = x.comp (fst _ intervalObject) := by
    apply Hom.ext
    intro k l z
    funext i
    exact (show ∀ (a b : Bool) (t : Fin 2), mid a b t t = a by decide)
      (x.app z.1 i) (y.app z.1 i) ((show Transfer.Arrow _ 1 from z.2) i)
  exact congrArg (fun d => curry (ev.comp (pair ((fst _ _).comp (fst P intervalObject)) d))) e

end
end RSTT.Simplicial.DirectedUniverse.Completeness
