import AbstractSoundness.Realization

/-!
# Changing classifiers

A map into the image of a context extension has one coordinate in
each classifier. Coordinates are related by a canonical bijection.
Using its graph avoids choosing inverses.
-/
namespace RSTT.Classifying.Realization.Classifier
open Semantics
universe o h t s o' h' t' s'
variable {N : CwF.{o,h,t,s}} {M : CwF.{o',h',t',s'}}
  {D : Realization N M} {X : N.Con} {A : N.Ty X}
  {Z W : M.Con} {u : M.Hom W (D.obj X)}
  {r s t : D.Classifier A}

/-- The coordinates come from the same map into the represented display. -/
def Correspond (r s : D.Classifier A) (u : M.Hom W (D.obj X)) (a b : M.Tm W) : Prop :=
  ∃ h : M.Hom W (D.obj (N.extend A)), M.comp (D.map (N.p A)) h = u ∧
    M.subTm r.generic h = a ∧ M.subTm s.generic h = b

variable {a b c : M.Tm W}

theorem Correspond.typed (e : Correspond r s u a b) :
    M.tp a = M.subTy r.code u ∧ M.tp b = M.subTy s.code u := by
  obtain ⟨h, rfl, rfl, rfl⟩ := e
  constructor <;> rw [M.tp_subTm, Classifier.typed, M.subTy_comp]

theorem Correspond.symm (e : Correspond r s u a b) : Correspond s r u b a := by
  obtain ⟨h, p, q, v⟩ := e
  exact ⟨h, p, v, q⟩

theorem Correspond.trans (e : Correspond r s u a b) (d : Correspond s t u b c) :
    Correspond r t u a c := by
  obtain ⟨w, _, _, unique⟩ := s.represent u b e.typed.2
  obtain ⟨h, p, q, v⟩ := e
  obtain ⟨k, l, m, n⟩ := d
  have hk := (unique h p v).trans (unique k l m).symm
  exact ⟨h, p, q, (congrArg (M.subTm t.generic) hk).trans n⟩

theorem Correspond.rebase (e : Correspond r s u a b) (g : M.Hom Z W) :
    Correspond r s (M.comp u g) (M.subTm a g) (M.subTm b g) := by
  obtain ⟨h, p, q, v⟩ := e
  exact ⟨M.comp h g, by rw [← M.assoc, p], by rw [← M.subTm_comp, q],
    by rw [← M.subTm_comp, v]⟩

theorem change (r s : D.Classifier A) (u : M.Hom W (D.obj X)) (a : M.Tm W)
    (e : M.tp a = M.subTy r.code u) :
    ∃ b, Correspond r s u a b ∧ ∀ b', Correspond r s u a b' → b' = b := by
  obtain ⟨h, p, q, unique⟩ := r.represent u a e
  refine ⟨_, ⟨h, p, q, rfl⟩, ?_⟩
  rintro _ ⟨k, l, m, rfl⟩
  exact congrArg (M.subTm s.generic) (unique k l m)

theorem interpret_change (r s : D.Classifier A) (x : N.At A) :
    Correspond r s (M.id (D.obj X)) (r.interpret x).val (s.interpret x).val :=
  ⟨D.map (N.graph x).val, by rw [← D.comp, (N.graph x).property, D.id], rfl, rfl⟩

end RSTT.Classifying.Realization.Classifier
