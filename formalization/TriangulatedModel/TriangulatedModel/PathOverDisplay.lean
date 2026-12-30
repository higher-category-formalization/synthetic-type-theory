import TriangulatedModel.DependentCarry

/-!
# Freeing the endpoint of a lift

A path lift with the initial value fixed and the endpoint free is
an extension problem for a vertex. This applies equally to paths
over the given curve and to paths in the terminal fiber.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace HomotopyPushout.Transport
open MonoidalCategory MonoidalClosed Identity
variable {B E D : Cubes.{u}} (p : E ⟶ B) (q : D ⟶ E)

variable {W : Cubes.{u}}

theorem edge_first :
    (edge p q ≫ curve p) ≫ evalAt false E = (origin p q ≫ q) ≫ Identity.singleton E := by
  rw [at_source]
  simp only [Contracts.src,path_ends,Category.assoc,Bool.false_eq_true,↓reduceIte]

theorem edge_last :
    (edge p q ≫ curve p) ≫ evalAt true E = tip p q ≫ Identity.singleton E := by
  rw [Category.assoc,path_ends,tip,Contracts.tgt,Category.assoc,Category.assoc]
  rfl

structure Route where
  first : Step p q ⟶ D
  motion : Step p q ⟶ (exp pathWeight).obj E
  start : motion ≫ evalAt false E = (first ≫ q) ≫ Identity.singleton E
  finish : motion ≫ evalAt true E = tip p q ≫ Identity.singleton E

def along : Route p q := ⟨origin p q,edge p q ≫ curve p,edge_first p q,edge_last p q⟩

def fixed (c : Carry p q) : Route p q where
  first := c.val
  motion := tip p q ≫ still pathWeight E
  start := by rw [Category.assoc,evalAt,still_pre,c.over]
  finish := by rw [Category.assoc,evalAt,still_pre]

namespace Route
variable (r : Route p q)

def seed : Step p q ⟶ (Identity.start q).pt :=
  pullback.lift (r.first ≫ Identity.singleton D) r.motion (by
    change _ ≫ (exp (𝟙_ SSet)).map q = r.motion ≫ evalAt false E
    rw [Category.assoc,Identity.singleton,still_natural,r.start,Category.assoc])

def problemAt : Frame p q ⟶ (boundary q).pt :=
  pullback.lift (endpoints (frame p q ≫ r.first) (endpoint p q))
    (frame p q ≫ r.motion) (by
      change _ ≫ (exp ends).map q =
        (frame p q ≫ r.motion) ≫ (pre (constant.map endInclusion)).app E
      rw [endpoints_post]
      apply endpoints_ext
      intro b
      rw [Category.assoc (frame p q ≫ r.motion),← evalAt_eq,endpoints_pre,
        Category.assoc (frame p q) r.motion]
      cases b
      · rw [r.start]
        simp only [Bool.false_eq_true,↓reduceIte,Category.assoc,Identity.singleton]
      · rw [r.finish,← Category.assoc,frame_base]
        rfl)

abbrev lifts := Extension (boundary q) (problemAt p q r)
abbrev forget := display (boundary q) (problemAt p q r)
abbrev path := pullback.fst (boundary q).π (problemAt p q r)

theorem criterion (b : W ⟶ Frame p q) (e : W ⟶ (exp pathWeight).obj D) :
    e ≫ (boundary q).π = b ≫ problemAt p q r ↔
      e ≫ evalAt false D = (b ≫ frame p q ≫ r.first) ≫ Identity.singleton D ∧
      e ≫ evalAt true D = (b ≫ endpoint p q) ≫ Identity.singleton D ∧
      e ≫ (exp pathWeight).map q = b ≫ frame p q ≫ r.motion := by
  have t : e ≫ (boundary q).π = b ≫ problemAt p q r ↔
      e ≫ (pre (constant.map endInclusion)).app D =
        b ≫ endpoints (frame p q ≫ r.first) (endpoint p q) ∧
      e ≫ (exp pathWeight).map q = b ≫ frame p q ≫ r.motion := by
    rw [← π_pre q endInclusion,← π_post q endInclusion,
      ← Category.assoc,← Category.assoc e]
    constructor
    · intro h
      rw [h,Category.assoc,Category.assoc]
      exact ⟨congrArg (b ≫ ·) (pullback.lift_fst _ _ _),
        congrArg (b ≫ ·) (pullback.lift_snd _ _ _)⟩
    · rintro ⟨h,k⟩
      apply (boundary q).isPullback.hom_ext
      · rw [h,Category.assoc]
        exact congrArg (b ≫ ·) (pullback.lift_fst _ _ _).symm
      · rw [k,Category.assoc]
        exact congrArg (b ≫ ·) (pullback.lift_snd _ _ _).symm
  rw [t,← and_assoc]
  apply and_congr_left'
  constructor
  · intro h
    rw [evalAt_eq,evalAt_eq,← Category.assoc e,h,Category.assoc,endpoints_pre,
       ← Category.assoc e,h,Category.assoc b (endpoints _ _),endpoints_pre]
    simp only [Bool.false_eq_true,↓reduceIte,Category.assoc,Identity.singleton,and_self]
  · rintro ⟨l,k⟩
    apply endpoints_ext
    intro v
    rw [Category.assoc,← evalAt_eq,Category.assoc b,endpoints_pre,← Category.assoc b]
    cases v
    · exact l
    · exact k

end Route
end HomotopyPushout.Transport
end RSTT.Triangulated
