import RezkComparison.Weight
import LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration

/-! Reading both triangles of the finite weight. The two inverse edges
of a map out of E need only agree in the homotopy category. -/
open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

namespace RSTT.RezkComparison
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

namespace Weight

variable {X : SSet.{u}} (e : Δ[1] ⟶ X) (s : Δ[2] ⟶ X)

theorem first_iff :
    first ≫ s = fstHorn ≫ e ↔
    X.δ 2 (yonedaEquiv s) = yonedaEquiv e ∧
    X.δ 1 (yonedaEquiv s) = X.σ 0 (X.δ 1 (yonedaEquiv e)) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
    ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_σ_comp,
    yonedaEquiv.injective.eq_iff, yonedaEquiv.injective.eq_iff]
  have x : horn₂₀.ι₀₁ ≫ first ≫ s = stdSimplex.δ (2 : Fin 3) ≫ s := horn.ι_ι_assoc _ _ _ _
  have y : horn₂₀.ι₀₂ ≫ first ≫ s = stdSimplex.δ (1 : Fin 3) ≫ s := horn.ι_ι_assoc _ _ _ _
  rw [← x, ← y]
  have u : horn₂₀.ι₀₁ ≫ fstHorn ≫ e = e := by rw [← Category.assoc,fst_edge,Category.id_comp]
  have v : horn₂₀.ι₀₂ ≫ fstHorn ≫ e = collapse ≫ src ≫ e := by
    rw [← Category.assoc, fst_long, Category.assoc]
  constructor
  · intro h
    rw [h]
    exact ⟨u,v⟩
  · exact fun h => horn₂₀.isPushout.hom_ext (h.1.trans u.symm) (h.2.trans v.symm)

theorem last_iff :
    last ≫ s = sndHorn ≫ e ↔
    X.δ 0 (yonedaEquiv s) = yonedaEquiv e ∧
    X.δ 1 (yonedaEquiv s) = X.σ 0 (X.δ 0 (yonedaEquiv e)) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
    ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_σ_comp,
    yonedaEquiv.injective.eq_iff, yonedaEquiv.injective.eq_iff]
  have x : horn₂₂.ι₁₂ ≫ last ≫ s = stdSimplex.δ (0 : Fin 3) ≫ s := horn.ι_ι_assoc _ _ _ _
  have y : horn₂₂.ι₀₂ ≫ last ≫ s = stdSimplex.δ (1 : Fin 3) ≫ s := horn.ι_ι_assoc _ _ _ _
  rw [← x, ← y]
  have u : horn₂₂.ι₁₂ ≫ sndHorn ≫ e = e := by rw [← Category.assoc,snd_edge,Category.id_comp]
  have v : horn₂₂.ι₀₂ ≫ sndHorn ≫ e = collapse ≫ tgt ≫ e := by
    rw [← Category.assoc, snd_long, Category.assoc]
  constructor
  · intro h
    rw [h]
    exact ⟨u,v⟩
  · exact fun h => horn₂₂.isPushout.hom_ext (h.2.trans v.symm) (h.1.trans u.symm)

def ofInverse (i : (Edge.mk' (yonedaEquiv e)).InvStruct) : E ⟶ X :=
  glue e (yonedaEquiv.symm i.homInvId.simplex) (yonedaEquiv.symm i.invHomId.simplex)
    ((first_iff _ _).mpr (by rw [Equiv.apply_symm_apply]; exact ⟨i.homInvId.d₂,i.homInvId.d₁⟩))
    ((last_iff _ _).mpr (by rw [Equiv.apply_symm_apply]; exact ⟨i.invHomId.d₀,i.invHomId.d₁⟩))

theorem ofInverse_edge (i : (Edge.mk' (yonedaEquiv e)).InvStruct) :
    edge ≫ ofInverse e i = e := glue_edge _ _

variable {x y : X _⦋0⦌}

theorem leftTriangle (f : Edge x y) (z : X _⦋2⦌)
    (d₂ : X.δ 2 z = f.edge) (d₁ : X.δ 1 z = (Edge.id x).edge) :
    ∃ g : Edge y x, Nonempty (f.CompStruct g (Edge.id x)) := by
  have s₁ : X.δ 1 (X.δ 0 z) = X.δ 0 (X.δ 2 z) :=
    (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ X (show (0 : Fin 2) ≤ 1 by decide)) z).symm
  have s₀ : X.δ 0 (X.δ 0 z) = X.δ 0 (X.δ 1 z) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ_self (i := (0 : Fin 2)) X) z
  rw [d₂,f.tgt_eq] at s₁
  rw [d₁,Edge.tgt_eq] at s₀
  exact ⟨Edge.mk _ s₁ s₀,⟨Edge.CompStruct.mk z d₂ rfl d₁⟩⟩

theorem rightTriangle (f : Edge x y) (z : X _⦋2⦌)
    (d₀ : X.δ 0 z = f.edge) (d₁ : X.δ 1 z = (Edge.id y).edge) :
    ∃ h : Edge y x, Nonempty (h.CompStruct f (Edge.id y)) := by
  have s₀ : X.δ 0 (X.δ 2 z) = X.δ 1 (X.δ 0 z) :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ X (show (0 : Fin 2) ≤ 1 by decide)) z
  have s₁ : X.δ 1 (X.δ 2 z) = X.δ 1 (X.δ 1 z) :=
    (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ_self (i := (1 : Fin 2)) X) z).symm
  rw [d₀,f.src_eq] at s₀
  rw [d₁,Edge.src_eq] at s₁
  exact ⟨Edge.mk _ s₁ s₀,⟨Edge.CompStruct.mk z rfl d₀ d₁⟩⟩

open Truncated.HomotopyCategory₂ in
theorem biInvertible [X.Quasicategory] (f : Edge x y) (g h : Edge y x)
    (l : f.CompStruct g (Edge.id x)) (r : h.CompStruct f (Edge.id y)) :
    Nonempty f.InvStruct := by
  apply (edge_invStruct_iff_isIso₂ f).mpr
  have lg := l.toTruncated.homotopyCategory₂_fac.trans (homMk_id _)
  have rh := r.toTruncated.homotopyCategory₂_fac.trans (homMk_id _)
  have e : homMk g.toTruncated = homMk h.toTruncated := by
    rw [← Category.id_comp (homMk g.toTruncated),← rh,Category.assoc,lg,Category.comp_id]
  exact ⟨⟨homMk g.toTruncated,lg,by rw [e,rh]⟩⟩

theorem inverse_of_map [X.Quasicategory] (d : E ⟶ X) :
    Nonempty (Edge.mk' (yonedaEquiv (edge ≫ d))).InvStruct := by
  let f := Edge.mk' (yonedaEquiv (edge ≫ d))
  have a := (first_iff (edge ≫ d) (l ≫ d)).mp (by rw [← Category.assoc,squareL,Category.assoc])
  have b := (last_iff (edge ≫ d) (r ≫ d)).mp (by rw [← Category.assoc,squareR,Category.assoc])
  obtain ⟨g,⟨i⟩⟩ := leftTriangle f _ a.1 a.2
  obtain ⟨h,⟨j⟩⟩ := rightTriangle f _ b.1 b.2
  exact biInvertible f g h i j

theorem iff_extension [X.Quasicategory] :
    Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct ↔ ∃ d : E ⟶ X, edge ≫ d = e := by
  constructor
  · rintro ⟨i⟩
    exact ⟨_,ofInverse_edge e i⟩
  · rintro ⟨d,rfl⟩
    exact inverse_of_map d

end Weight

end
end RSTT.RezkComparison
