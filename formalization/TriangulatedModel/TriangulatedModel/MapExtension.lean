import TriangulatedModel.MapEvaluation
import TriangulatedModel.Fibrant

/-!
# Extending equivalences while fixing a target code

First transport the domain and the map by small equivalence extension.
Then realign the extended domain code over the given monomorphism.
The uniqueness clause of exponential transposition recovers the entire
original function code strictly.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Universe.Maps
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] kanQuillenModelCategory

variable {A B Q : Cubes.{u+1}}

def present (a : A ⟶ base.{u}) : Data A (source a) where
  x := a ≫ src
  y := a ≫ tgt
  p := dom a
  arg := arg a
  val := atCode a ≫ img a
  square := source_sq a
  out := by rw [Category.assoc,(target_sq a).w,← Category.assoc,atCode_over]

theorem labels (a z : A ⟶ base.{u}) (hx : z ≫ src = a ≫ src) (hy : z ≫ tgt = a ≫ tgt) :
    z ≫ ends = (present a).label := by
  apply prod.hom_ext
  · rw [Category.assoc, Data.label, prod.lift_fst]; exact hx
  · rw [Category.assoc, Data.label, prod.lift_snd]; exact hy

theorem present_code (a : A ⟶ base.{u}) : a = (present a).code := by
  apply ((present a).classify_iff a (labels a a rfl rfl)).mpr
  exact (atCode_result a (k := 𝟙 _) (Category.id_comp _) (Category.id_comp _) _).symm.trans
    (Category.id_comp _)

theorem result_congr {x x' : A ⟶ Total.{u}} {k k' : A ⟶ base.{u}}
    {h : x ≫ generic = k ≫ src} {h' : x' ≫ generic = k' ≫ src}
    (e : x = x') (d : k = k') : result h = result h' := by
  cases e
  cases d
  rfl

theorem Data.restrict (D : Data B Q) (a : A ⟶ base.{u}) (i : A ⟶ B) (k : source a ⟶ Q)
    (hx : i ≫ D.x = a ≫ src) (hy : i ≫ D.y = a ≫ tgt)
    (kp : k ≫ D.p = dom a ≫ i) (ka : k ≫ D.arg = Maps.arg a)
    (kv : k ≫ D.val = atCode a ≫ img a) : i ≫ D.code = a := by
  have w : (i ≫ D.code) ≫ ends = (present a).label :=
    labels a _ (by rw [Category.assoc,D.code_src,hx]) (by rw [Category.assoc,D.code_tgt,hy])
  refine Eq.trans (((present a).classify_iff (i ≫ D.code) w).mpr ?_) (present_code a).symm
  have e := congrArg (fun t => k ≫ t) D.beta
  rw [result_natural,kv] at e
  refine Eq.trans (result_congr ka.symm ?_) e
  change dom a ≫ i ≫ D.code = k ≫ D.p ≫ D.code
  rw [← Category.assoc k,kp,Category.assoc]

theorem extend (i : A ⟶ B) [Mono i] (hA : CellSmall A) (hB : CellSmall B)
    (a : A ⟶ base.{u}) (b : B ⟶ U.{u}) (w : a ≫ tgt = i ≫ b)
    (h : WeakEquivalence (atCode a)) :
    ∃ f : B ⟶ base.{u}, i ≫ f = a ∧ f ≫ tgt = b ∧ WeakEquivalence (atCode f) := by
  let q := pullback.fst b generic
  let v := pullback.snd b generic
  have t : IsPullback v q generic b := (IsPullback.of_hasPullback b generic).flip
  obtain ⟨sv,fq⟩ := (recognized q).mp ⟨b,v,t⟩
  obtain ⟨ss,fs⟩ := (recognized (dom a)).mp ⟨_,_,source_sq a⟩
  let m := pullback.lift (cod a ≫ i) (img a) (show (cod a ≫ i) ≫ b = img a ≫ generic by
    rw [Category.assoc,← w,(target_sq a).w])
  have mq : m ≫ q = cod a ≫ i := pullback.lift_fst _ _ _
  have mv : m ≫ v = img a := pullback.lift_snd _ _ _
  have r : IsPullback (cod a) m i q := by
    apply IsPullback.of_bot _ mq.symm t.flip
    rw [mv,← w]
    exact (target_sq a).flip
  obtain ⟨Q,k,f,e,s,hq,hf,hQ⟩ := small_equivalence_extension i (dom a) q (cod a) m r
    (atCode a) (atCode_over a) (cells_of_small _ ss hA) hA hB (cells_of_small _ sv hB)
  obtain ⟨c,u,t',ic,ku⟩ := relative s.flip (source_sq a) (small_of_cells (f ≫ q) hQ)
  let D : Data B Q := ⟨c,b,f ≫ q,u,f ≫ v,t', by rw [Category.assoc,t.w,Category.assoc]⟩
  refine ⟨D.code, D.restrict a i k ic w.symm s.w.symm ku ?_, D.code_tgt, D.weak f t rfl rfl⟩
  change k ≫ f ≫ v = _
  rw [← Category.assoc,e,Category.assoc,mv]

end RSTT.Triangulated.Universe.Maps
