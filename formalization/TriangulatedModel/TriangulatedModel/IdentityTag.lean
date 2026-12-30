import TriangulatedModel.IdentityCylinder

/-!
# Coding a relative identity in a classified family

A change of presentation by a pullback preserves the full path
display. In particular the resulting comparison is cartesian over
the pair of coded endpoints for every parameter object.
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



namespace Identity
open MonoidalCategory MonoidalClosed HomotopyPushout
variable {B E V W D X : Cubes.{u}}

variable {d : D ⟶ X} {p : E ⟶ B} {i : D ⟶ E} {j : X ⟶ B}
    (s : IsPullback i d p j) (a b : W ⟶ D) (h : a ≫ d = b ≫ d)

def label (s : IsPullback i d p j) (a b : W ⟶ D) (h : a ≫ d = b ≫ d) : W ⟶ pullback p p :=
  pullback.lift (a ≫ i) (b ≫ i)
    (by rw [Category.assoc,s.w,Category.assoc,s.w,← Category.assoc,h,Category.assoc])

include s h

@[reassoc] theorem label_fst : label s a b h ≫ left p = a ≫ i :=
  pullback.lift_fst _ _ _

@[reassoc] theorem label_snd : label s a b h ≫ right p = b ≫ i :=
  pullback.lift_snd _ _ _

theorem tag_exists :
    ∃ t : space d a b h ⟶ Path p,
      trace p (left p) (right p) pullback.condition t = trace d a b h (𝟙 _) ≫ i ∧
      t ≫ eval p = over d a b h ≫ label s a b h := by
  apply pack_exists
  · rw [← Category.assoc,trace_end,Category.id_comp,Category.assoc,Category.assoc,label_fst]
    rfl
  · rw [← Category.assoc,trace_end,Category.id_comp,Category.assoc,Category.assoc,label_snd]
    rfl
  · rw [Category.assoc,s.w,← Category.assoc,trace_base,Category.id_comp,
      Category.assoc,Category.assoc,Category.assoc,Category.assoc,
      label_fst_assoc,s.w]

def tag := (tag_exists s a b h).choose
theorem tag_eval : tag s a b h ≫ eval p = over d a b h ≫ label s a b h :=
  (tag_exists s a b h).choose_spec.2

abbrev unroll (p : E ⟶ B) (t : V ⟶ Path p) := trace p (left p) (right p) pullback.condition t

theorem tag_trace (v : V ⟶ space d a b h) :
    unroll p (v ≫ tag s a b h) = trace d a b h v ≫ i := by
  have e : unroll p (tag s a b h) = trace d a b h (𝟙 _) ≫ i :=
    (tag_exists s a b h).choose_spec.1
  have z : unroll p (v ≫ tag s a b h) = weight ◁ v ≫ unroll p (tag s a b h) := by
    rw [unroll,unroll,trace,trace,Category.assoc,uncurry_natural_left]
  rw [z,e,trace,trace,Category.id_comp,uncurry_natural_left,Category.assoc]

theorem tag_lift (t : V ⟶ Path p) (k : V ⟶ W) (w : t ≫ eval p = k ≫ label s a b h) :
    ∃ m : V ⟶ space d a b h, m ≫ tag s a b h = t ∧ m ≫ over d a b h = k := by
  have eq : unroll p t ≫ p = (CartesianMonoidalCategory.snd weight _ ≫ k ≫ a ≫ d) ≫ j := by
    rw [unroll,trace_base]
    change _ ≫ t ≫ eval p ≫ _ = _
    rw [← Category.assoc t,w,Category.assoc,label_fst_assoc,Category.assoc,s.w,
      Category.assoc,Category.assoc]
  let c := s.lift _ _ eq
  have ci : c ≫ i = unroll p t := s.lift_fst _ _ _
  have cd : c ≫ d = CartesianMonoidalCategory.snd weight _ ≫ k ≫ a ≫ d := s.lift_snd _ _ _
  have ct (e : Bool) : endPoint e _ ≫ c = k ≫ (if e then b else a) := by
    apply s.hom_ext
    · rw [Category.assoc,ci,unroll,trace_end,Category.assoc k]
      change t ≫ eval p ≫ _ = _
      rw [← Category.assoc,w,Category.assoc]
      cases e
      · exact congrArg (k ≫ ·) (label_fst _ _ _ _)
      · exact congrArg (k ≫ ·) (label_snd _ _ _ _)
    · rw [Category.assoc,cd,← Category.assoc,endPoint_snd,Category.id_comp,Category.assoc]
      cases e
      · rfl
      · exact congrArg (k ≫ ·) h
  obtain ⟨v,hv,hk⟩ := pack_exists d a b h k c (ct false) (ct true) cd
  refine ⟨v,?_,hk⟩
  apply trace_ext p (left p) (right p) pullback.condition
  · exact (tag_trace s a b h v).trans ((congrArg (· ≫ i) hv).trans ci)
  · change _ ≫ eval p = t ≫ eval p
    rw [Category.assoc,tag_eval,← Category.assoc,hk,w]

theorem tag_square : IsPullback (tag s a b h) (over d a b h) (eval p) (label s a b h) := by
  refine IsPullback.mk' (tag_eval _ _ _ _) ?_ (fun _ t k w => tag_lift s a b h t k w)
  intro V f g e k
  refine trace_ext _ _ _ _ _ ?_ k
  apply s.hom_ext
  · rw [← tag_trace s,← tag_trace s,e]
  · rw [trace_base,trace_base,← Category.assoc f,← Category.assoc g,k]

end Identity
end RSTT.Triangulated
