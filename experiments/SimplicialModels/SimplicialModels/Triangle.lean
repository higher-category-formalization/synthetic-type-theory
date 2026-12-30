import SimplicialModels.Restriction

/-!
# RS 3.6 as a computation under every parameter

The boundary point need not lie in the original triangle away from the
second guard. The first guard supplies a different point on the diagonal.
-/
namespace RSTT.Simplicial.Families.Rect
open Ordinary Transfer Transfer.Double TriangleRetract
universe u w
variable {n m : Nat} {B : Base theory n} {G : Profile m}
  {X : Double.{u}} {W : Double.{w}}

def guards {p : Point sig n} (w : WF B.cube B.faces) (h : Typed B.cube p (power 2)) :
    Guards B (simplex 2) (le p.fst p.snd) (le p.snd p.fst) (TriangleRetract.diag p) p :=
  ⟨⟨w,leTotal h.fst h.snd⟩, .pair h.fst h.fst, h,
    diagMember (B := B.add _) (w.cons (leForm h.fst h.snd)) h,
    bySlot (w.cons (leForm h.snd h.fst)) .here,
    diagEq (B := B.add _) h
      (bySlot (w.cons (.conj (leForm h.fst h.snd) (leForm h.snd h.fst))) .here)⟩

abbrev source := Kind.diag (simplex 2) .atom
abbrev target := Kind.diag square .atom

def outward (G : Profile m) (w : WF B.cube B.faces) :
    Code B G (.lam (TriangleRetract.extend (.var 0))) (.arr source target) :=
  .lam (.abs (.paste (.var 0) (guards (B := B.over square)
    (BaseMap.enter (B := B) w square).wf (.var 0))))

def inward (G : Profile m) (w : WF B.cube B.faces) :
    Code B G (.lam (TriangleRetract.restrict (.var 0))) (.arr target source) :=
  Code.restriction G .atom w TriangleRetract.inclusion

noncomputable section

/-- The chosen point in the triangle as a function of the arbitrary
parameter and the free square coordinate. -/
def fold (e : Env X W B G) (w : WF B.cube B.faces) :
    Hom (prod W (geo square)) (geo (simplex 2)) :=
  (guards (B := B.over square) (BaseMap.enter (B := B) w square).wf
    (.var 0)).map.comp (e.fresh square).pt

theorem onTriangle (e : Env X W B G) (w : WF B.cube B.faces) :
    (fold e w).comp (base W (embed TriangleRetract.inclusion)) = snd _ _ := by
  apply Hom.ext
  intro m n z
  apply Subtype.ext
  let a := (e.fresh square).pt.app (z.1, (embed TriangleRetract.inclusion).app z.2)
  let h := guards (B := B.over square) (BaseMap.enter (B := B) w square).wf (.var 0)
  have k : (chain m).test a.val (le (.snd (.var 0)) (.fst (.var 0))) := z.2.property.2
  exact h.choose_right a k

theorem computation (e : Env X W B G) (w : WF B.cube B.faces)
    (f : Hom W (Double.power (geo (simplex 2)) X)) :
    (outward G w).applyTo e f =
      curry ((uncurry f).comp (pair (fst _ _) (fold e w))) := by
  erw [outward,Code.apply_lam,Code.openAbs]
  rfl

theorem retract (e : Env X W B G) (w : WF B.cube B.faces)
    (f : Hom W (Double.power (geo (simplex 2)) X)) :
    (inward G w).applyTo e ((outward G w).applyTo e f) = f := by
  erw [inward,Code.applies,computation, ← curry_restrict]
  have h : (pair (fst W (geo square)) (fold e w)).comp (base W (embed TriangleRetract.inclusion)) =
      .id (prod W (geo (simplex 2))) :=
    Hom.ext fun z => Prod.ext rfl (Hom.at (onTriangle e w) z)
  exact (congrArg curry (congrArg (uncurry f).comp h)).trans (curry_uncurry _)

end
end RSTT.Simplicial.Families.Rect
