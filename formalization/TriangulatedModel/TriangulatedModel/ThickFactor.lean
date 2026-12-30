import TriangulatedModel.ThickRelative

/-! Sorting detects exactly the arrows factoring through simplices.
The finite chain must contain all components of the substitution,
including the images of pairs that are incomparable in its source. -/

open CategoryTheory Opposite TinyInterval.Derived
open scoped Simplicial
namespace RSTT.IntervalSite
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {P Q : Object}

def support (p : Q ⟶ P) (x : Points P) :=
  ∀ y : Points P, reindex p (principal x) ≤ reindex p (principal y) → y ≤ x

theorem support_base (p : Q ⟶ P) (x : Points Q) : support p (p.base x) := by
  classical
  intro y h
  have e := h.1 x
  change (if p.base x ≤ p.base x then (1 : Fin 2) else 0) ≤ (if y ≤ p.base x then 1 else 0) at e
  by_contra t
  rw [ite_eq_left le_rfl,ite_eq_right t] at e
  exact absurd e (by decide)

theorem support_pair (p : Q ⟶ P) (z : Points Q × Points Q) :
    support p (p.pair z).1 ∧ support p (p.pair z).2 := by
  classical
  constructor
  · intro y h
    have e := (h.2 z).1
    let u := (p.pair z).1
    change (if u ≤ u then (1 : Fin 2) else 0) ≤ (if y ≤ u then 1 else 0) at e
    by_contra t
    rw [ite_eq_left le_rfl,ite_eq_right t] at e
    exact absurd e (by decide)
  · intro y h
    have e := (h.2 z).2
    let u := (p.pair z).2
    change (if u ≤ u then (1 : Fin 2) else 0) ≤ (if y ≤ u then 1 else 0) at e
    by_contra t
    rw [ite_eq_left le_rfl,ite_eq_right t] at e
    exact absurd e (by decide)

theorem support_total (p : Q ⟶ P) (s : Sorted p) (x y : Subtype (support p)) :
    x ≤ y ∨ y ≤ x :=
  (s y x).imp (y.property x) (x.property y)

def factorMap (p : Q ⟶ P) {n : ℕ} (e : Fin (n+1) ≃o Subtype (support p)) :
    Q ⟶ chain.obj ⦋n⦌ where
  base := ⟨fun x => e.symm ⟨p.base x,support_base p x⟩,fun _ _ h => e.symm.monotone (p.base.monotone h)⟩
  pair z := (e.symm ⟨_,(support_pair p z).1⟩,e.symm ⟨_,(support_pair p z).2⟩)
  agrees x y h := by
    dsimp
    exact Prod.ext (congrArg e.symm (Subtype.ext (congrArg Prod.fst (p.agrees x y h))))
      (congrArg e.symm (Subtype.ext (congrArg Prod.snd (p.agrees x y h))))

def factorInclusion (p : Q ⟶ P) {n : ℕ} (e : Fin (n+1) ≃o Subtype (support p)) :
    chain.obj ⦋n⦌ ⟶ P :=
  standard (show Fin (n+1) →o Points P from ⟨fun x => (e x).val,fun _ _ h => e.monotone h⟩)

theorem factor_eq (p : Q ⟶ P) {n : ℕ} (e : Fin (n+1) ≃o Subtype (support p)) :
    factorMap p e ≫ factorInclusion p e = p := by
  apply Map.ext
  · exact fun x => congrArg Subtype.val (e.apply_symm_apply ⟨_,support_base p x⟩)
  · exact fun x y => Prod.ext
      (congrArg Subtype.val (e.apply_symm_apply ⟨_,(support_pair p (x,y)).1⟩))
      (congrArg Subtype.val (e.apply_symm_apply ⟨_,(support_pair p (x,y)).2⟩))

theorem factors (p : Q ⟶ P) (s : Sorted p) :
    ∃ (n : ℕ) (a : Q ⟶ chain.obj ⦋n⦌) (b : chain.obj ⦋n⦌ ⟶ P), a ≫ b = p := by
  classical
  let : Finite (Points P) := finitePoints P.shape
  let T := Subtype (support p)
  let : Nonempty T := ⟨⟨_,support_base p (Triangulated.Interval.origin Q.shape)⟩⟩
  let : LinearOrder T :=
    { (inferInstance : PartialOrder T) with
      le_total := support_total p s
      toDecidableLE := Classical.decRel _ }
  let : Fintype T := Fintype.ofFinite _
  have h : 0 < Fintype.card T := Fintype.card_pos
  let n := Fintype.card T - 1
  let e := Fintype.orderIsoFinOfCardEq T (show Fintype.card T = n + 1 by omega)
  exact ⟨n,factorMap p e,factorInclusion p e,factor_eq p e⟩

theorem sorted_comp {d : SimplexCategory} (a : Q ⟶ chain.obj d) (b : chain.obj d ⟶ P) :
    Sorted (a ≫ b) := by
  intro x y
  exact (comparable (d := d) (reindex b (principal x)) (reindex b (principal y))).imp
    (fun h => restrict_mono a h) (fun h => restrict_mono a h)

end
end RSTT.IntervalSite
