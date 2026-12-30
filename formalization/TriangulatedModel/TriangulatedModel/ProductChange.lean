import TriangulatedModel.UniversalProduct

/-! # Beck–Chevalley for actual dependent product displays -/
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



namespace Products
variable {D E B D' E' B' X : Cubes.{u}}
    {q : D ⟶ E} {p : E ⟶ B} {q' : D' ⟶ E'} {p' : E' ⟶ B'}
    {i : D ⟶ D'} {j : E ⟶ E'} {k : B ⟶ B'}
    (s : IsPullback j p p' k) (t : IsPullback i q q' j)

include s t

theorem comparison_exists :
    ∃! a : object p q ⟶ object p' q', a ≫ display p' q' = display p q ≫ k ∧
      ∃ r : pullback (display p q) p ⟶ pullback (display p' q') p',
        r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a ∧
        r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ j ∧
        r ≫ ev p' q' = ev p q ≫ i :=
  universal _ _ ((IsPullback.of_hasPullback (display p q) p).flip.paste_horiz s) _
    (by rw [Category.assoc,t.w,ev_over_assoc])

def comparison := (comparison_exists s t).exists.choose
def compareArg := (comparison_exists s t).exists.choose_spec.2.choose

@[reassoc] theorem comparison_over :
    comparison s t ≫ display p' q' = display p q ≫ k :=
  (comparison_exists s t).exists.choose_spec.1

@[reassoc] theorem compareArg_fst :
    compareArg s t ≫ pullback.fst _ _ = pullback.fst _ _ ≫ comparison s t :=
  (comparison_exists s t).exists.choose_spec.2.choose_spec.1

@[reassoc] theorem compareArg_snd :
    compareArg s t ≫ pullback.snd _ _ = pullback.snd _ _ ≫ j :=
  (comparison_exists s t).exists.choose_spec.2.choose_spec.2.1

@[reassoc] theorem compareArg_ev :
    compareArg s t ≫ ev p' q' = ev p q ≫ i :=
  (comparison_exists s t).exists.choose_spec.2.choose_spec.2.2

theorem comparison_ext (f g : X ⟶ object p q) (e : f ≫ comparison s t = g ≫ comparison s t)
    (h : f ≫ display p q = g ≫ display p q) : f = g := by
  let x := f ≫ display p q
  let a : pullback x p ⟶ pullback (display p q) p := argument p (show f ≫ display p q = x from rfl)
  let b : pullback x p ⟶ pullback (display p q) p := argument p (show g ≫ display p q = x from h.symm)
  have af : a ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f := pullback.lift_fst _ _ _
  have bf : b ≫ pullback.fst _ _ = pullback.fst _ _ ≫ g := pullback.lift_fst _ _ _
  have ag : a ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have bg : b ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have ab : a ≫ compareArg s t = b ≫ compareArg s t := by
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc,compareArg_fst,← Category.assoc,af,
        ← Category.assoc b,bf,Category.assoc,e,Category.assoc]
    · rw [Category.assoc,Category.assoc,compareArg_snd,← Category.assoc,ag,
        ← Category.assoc b,bg]
  have evs : a ≫ ev p q = b ≫ ev p q := by
    apply t.hom_ext
    · rw [Category.assoc,Category.assoc,← compareArg_ev s t,← Category.assoc,ab,Category.assoc]
    · rw [Category.assoc,Category.assoc,ev_over,ag,bg]
  exact (universal p q (IsPullback.of_hasPullback x p).flip (a ≫ ev p q)
    (by rw [Category.assoc,ev_over,ag])).unique ⟨rfl,a,af,ag,rfl⟩ ⟨h.symm,b,bf,bg,evs.symm⟩

theorem comparison_lift (u : X ⟶ object p' q') (x : X ⟶ B)
    (e : u ≫ display p' q' = x ≫ k) :
    ∃ f : X ⟶ object p q, f ≫ comparison s t = u ∧ f ≫ display p q = x := by
  let a := pullback.fst x p
  let b := pullback.snd x p
  have h : (a ≫ u) ≫ display p' q' = (b ≫ j) ≫ p' := by
    rw [Category.assoc,e,Category.assoc,s.w,← Category.assoc,← Category.assoc b]
    exact congrArg (· ≫ k) pullback.condition
  let r := pullback.lift _ _ h
  have ra : r ≫ pullback.fst _ _ = a ≫ u := pullback.lift_fst _ _ _
  have rb : r ≫ pullback.snd _ _ = b ≫ j := pullback.lift_snd _ _ _
  have w : (r ≫ ev p' q') ≫ q' = b ≫ j := by rw [Category.assoc,ev_over,rb]
  let m := t.lift _ _ w
  have mi : m ≫ i = r ≫ ev p' q' := t.lift_fst _ _ _
  have mq : m ≫ q = b := t.lift_snd _ _ _
  obtain ⟨f,⟨hf,z,za,zb,zm⟩,_⟩ := universal p q (IsPullback.of_hasPullback x p).flip m mq
  refine ⟨f,?_,hf⟩
  apply (universal p' q' ((IsPullback.of_hasPullback x p).flip.paste_horiz s) (r ≫ ev p' q') w).unique
  · refine ⟨?_,z ≫ compareArg s t,?_,?_,?_⟩
    · rw [Category.assoc,comparison_over,← Category.assoc,hf]
    · rw [Category.assoc,compareArg_fst,← Category.assoc,za,Category.assoc]
    · rw [Category.assoc,compareArg_snd,← Category.assoc,zb]
    · rw [Category.assoc,compareArg_ev,← Category.assoc,zm,mi]
  · exact ⟨e,r,ra,rb,rfl⟩

theorem comparison_square : IsPullback (comparison s t) (display p q) (display p' q') k :=
  IsPullback.mk' (comparison_over s t) (fun _ => comparison_ext s t)
    (fun _ => comparison_lift s t)

end Products
end RSTT.Triangulated
