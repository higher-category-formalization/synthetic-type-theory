import Foundation.Semantics.Comprehension

/-!
# Classifying realized projections

A functor realizing contexts preserves chosen pullback squares. A
classifier of a single realized projection supplies its generic term and
its universal property in the target. No action on terms is specified.
-/
namespace RSTT.Classifying
open Semantics

universe o h t s o' h' t' s'
variable {N : CwF.{o,h,t,s}} {M : CwF.{o',h',t',s'}}

structure Realization (N : CwF.{o,h,t,s}) (M : CwF.{o',h',t',s'}) where
  obj : N.Con → M.Con
  map : {X Y : N.Con} → N.Hom X Y → M.Hom (obj X) (obj Y)
  id : ∀ X, map (N.id X) = M.id (obj X)
  comp : ∀ {X Y Z} (f : N.Hom Y X) (g : N.Hom Z Y), map (N.comp f g) = M.comp (map f) (map g)
  pullback : ∀ {X Y} (A : N.Ty X) (f : N.Hom Y X) (B : N.Ty Y) (e : B = N.subTy A f),
    M.Cartesian (map f) (map (N.p A)) (map (N.p B)) (map (N.lift A f B e))

namespace Realization

variable {X Y Z : N.Con} {A : N.Ty X} {B : N.Ty Y} {C : N.Ty Z}
  {f : N.Hom Y X} {g : N.Hom Z Y} {D : Realization N M}

def identity (N : CwF) : Realization N N where
  obj X := X
  map f := f
  id _ := rfl
  comp _ _ := rfl
  pullback _ _ _ e := ⟨N.p_lift e, fun u v h => N.lift_pullback e u v h⟩

/-- A name in the target for a display that may only be isomorphic to the
target's chosen comprehension. -/
structure Classifier (D : Realization N M) (A : N.Ty X) where
  code : M.Ty (D.obj X)
  generic : M.Tm (D.obj (N.extend A))
  typed : M.tp generic = M.subTy code (D.map (N.p A))
  represent : ∀ {W : M.Con} (u : M.Hom W (D.obj X)) (a : M.Tm W),
    M.tp a = M.subTy code u →
    ∃ h : M.Hom W (D.obj (N.extend A)), M.comp (D.map (N.p A)) h = u ∧
      M.subTm generic h = a ∧ ∀ j, M.comp (D.map (N.p A)) j = u → M.subTm generic j = a → j = h

namespace Classifier

def canonical (A : N.Ty X) : (identity N).Classifier A where
  code := A
  generic := N.q A
  typed := N.tp_q A
  represent u a e := ⟨N.pair A u a e, N.p_pair .., N.q_pair .., fun _ p q =>
    N.hom_ext A (p.trans (N.p_pair ..).symm) (q.trans (N.q_pair ..).symm)⟩

theorem ext {r s : D.Classifier A} (c : r.code = s.code) (v : r.generic = s.generic) :
    r = s := by
  cases r; cases s
  cases c; cases v
  rfl

/-- Transport any classifier along any source map. The target type is
literally the substituted type. No global selection of classifiers enters. -/
def pull (r : D.Classifier A) (f : N.Hom Y X) (B : N.Ty Y) (e : B = N.subTy A f) :
    D.Classifier B where
  code := M.subTy r.code (D.map f)
  generic := M.subTm r.generic (D.map (N.lift A f B e))
  typed := by
    rw [M.tp_subTm, r.typed, M.subTy_comp, M.subTy_comp, (D.pullback A f B e).comm]
  represent := by
    intro W u a h
    rw [M.subTy_comp] at h
    obtain ⟨v, pv, qv, uv⟩ := r.represent (M.comp (D.map f) u) a h
    obtain ⟨w, pw, kw, uw⟩ := (D.pullback A f B e).factor u v pv.symm
    refine ⟨w, pw, ?_, ?_⟩
    · rw [M.subTm_comp, kw, qv]
    intro j pj qj
    apply uw j pj
    apply uv
    · rw [← M.assoc, (D.pullback A f B e).comm, M.assoc, pj]
    · rw [M.subTm_comp] at qj
      exact qj

theorem pull_id (r : D.Classifier A) : r.pull (N.id X) A (N.subTy_id _).symm = r := by
  apply ext
  · simp only [pull, D.id, M.subTy_id]
  · simp only [pull, N.lift_id, D.id, M.subTm_id]

theorem pull_comp (r : D.Classifier A) (e : B = N.subTy A f) (d : C = N.subTy B g) :
    (r.pull f B e).pull g C d = r.pull (N.comp f g) C (by rw [d, e, N.subTy_comp]) := by
  apply ext
  · simp only [pull, M.subTy_comp, D.comp]
  · simp only [pull, M.subTm_comp, ← D.comp, N.lift_comp e d]

/-- Read the generic variable on the image of the term's section. -/
def interpret (r : D.Classifier A) (a : N.At A) : M.At r.code :=
  ⟨M.subTm r.generic (D.map (N.graph a).val), by
    rw [M.tp_subTm, r.typed, M.subTy_comp, ← D.comp, (N.graph a).property, D.id, M.subTy_id]⟩

theorem interpret_pull (r : D.Classifier A) (a : N.At A) (f : N.Hom Y X) :
    (r.pull f _ rfl).interpret (N.reindex a f) = M.reindex (r.interpret a) (D.map f) := by
  apply Subtype.ext
  simp only [interpret, pull, CwF.reindex, M.subTm_comp, ← D.comp]
  exact congrArg (fun h => M.subTm r.generic (D.map h)) (N.lift_graph a f)

theorem interpret_canonical (a : N.At A) :
    (canonical A).interpret a = a := N.read_graph a

/-- A term comparison can be tested on the images of the two graphs.
Reflecting equality requires an additional faithfulness hypothesis. -/
theorem interpret_eq_iff (r : D.Classifier A) (a b : N.At A) :
    r.interpret a = r.interpret b ↔ D.map (N.graph a).val = D.map (N.graph b).val := by
  constructor
  · intro e
    obtain ⟨w, _, _, hw⟩ := r.represent (M.id (D.obj X)) (r.interpret b).val
      (by rw [(r.interpret b).property, M.subTy_id])
    apply Eq.trans (b := w)
    · exact hw _ (by rw [← D.comp, (N.graph a).property, D.id]) (congrArg Subtype.val e)
    · exact (hw _ (by rw [← D.comp, (N.graph b).property, D.id]) rfl).symm
  · intro h
    exact Subtype.ext (congrArg (M.subTm r.generic) h)

end Classifier
end Realization
end RSTT.Classifying
