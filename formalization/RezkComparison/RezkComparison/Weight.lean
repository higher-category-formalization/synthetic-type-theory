module

public import LeanFormalizations.CompleteSegalSpaces.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-! The finite weight E of RS A.24. Attach one triangle along the
first outer horn and a second along the last outer horn, with the two
long edges constant. The short reverse edges remain independent. -/
@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RSTT.RezkComparison
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

namespace Weight

abbrev src := stdSimplex.{u}.δ (1 : Fin 2)
abbrev tgt := stdSimplex.{u}.δ (0 : Fin 2)
abbrev collapse := stdSimplex.{u}.σ (0 : Fin 1)

theorem src_collapse : src.{u} ≫ collapse = 𝟙 _ :=
  stdSimplex.isTerminalObj₀.hom_ext _ _
theorem tgt_collapse : tgt.{u} ≫ collapse = 𝟙 _ :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

def fstHorn : (Λ[2, 0] : SSet.{u}) ⟶ Δ[1] :=
  horn₂₀.isPushout.desc (𝟙 _) (collapse ≫ src) (by
    rw [Category.comp_id,← Category.assoc,src_collapse,Category.id_comp])

def sndHorn : (Λ[2, 2] : SSet.{u}) ⟶ Δ[1] :=
  horn₂₂.isPushout.desc (collapse ≫ tgt) (𝟙 _) (by
    rw [Category.comp_id,← Category.assoc,tgt_collapse,Category.id_comp])

abbrev first := (horn.{u} 2 0).ι
abbrev last := (horn.{u} 2 2).ι
abbrev L : SSet.{u} := pushout first fstHorn
abbrev leftIn : (Δ[2] : SSet.{u}) ⟶ L := pushout.inl _ _
abbrev midIn : (Δ[1] : SSet.{u}) ⟶ L := pushout.inr _ _
abbrev E : SSet.{u} := pushout last (sndHorn ≫ midIn)
abbrev r : (Δ[2] : SSet.{u}) ⟶ E := pushout.inl _ _
abbrev incl : L.{u} ⟶ E := pushout.inr _ _
abbrev l := leftIn.{u} ≫ incl
abbrev edge := midIn.{u} ≫ incl
abbrev source := src.{u} ≫ edge

theorem squareL : first.{u} ≫ l = fstHorn ≫ edge := by
  rw [l,edge, ← Category.assoc, pushout.condition,Category.assoc]

theorem squareR : last.{u} ≫ r = sndHorn ≫ edge :=
  pushout.condition.trans (Category.assoc _ _ _)

theorem fst_edge : horn₂₀.ι₀₁.{u} ≫ fstHorn = 𝟙 _ :=
  horn₂₀.isPushout.inl_desc _ _ _
theorem fst_long : horn₂₀.ι₀₂.{u} ≫ fstHorn = collapse ≫ src :=
  horn₂₀.isPushout.inr_desc _ _ _
theorem snd_edge : horn₂₂.ι₁₂.{u} ≫ sndHorn = 𝟙 _ :=
  horn₂₂.isPushout.inr_desc _ _ _
theorem snd_long : horn₂₂.ι₀₂.{u} ≫ sndHorn = collapse ≫ tgt :=
  horn₂₂.isPushout.inl_desc _ _ _

variable {X : SSet.{u}}
def glue (e : Δ[1] ⟶ X) (s t : Δ[2] ⟶ X) (a : first ≫ s = fstHorn ≫ e)
    (b : last ≫ t = sndHorn ≫ e) : E ⟶ X :=
  pushout.desc t (pushout.desc s e a) (by rw [Category.assoc, midIn, pushout.inr_desc]; exact b)

theorem ext {f g : E ⟶ X} (he : edge ≫ f = edge ≫ g) (hl : l ≫ f = l ≫ g)
    (hr : r ≫ f = r ≫ g) : f = g := by
  apply pushout.hom_ext hr
  apply pushout.hom_ext
  · simpa only [l, Category.assoc] using hl
  · simpa only [edge, Category.assoc] using he

variable {e : Δ[1] ⟶ X} {s t : Δ[2] ⟶ X}
variable (a : first ≫ s = fstHorn ≫ e) (b : last ≫ t = sndHorn ≫ e)

@[reassoc] theorem glue_edge : edge ≫ glue e s t a b = e := by
  rw [edge,glue,Category.assoc,incl,pushout.inr_desc,midIn,pushout.inr_desc]
@[reassoc] theorem glue_left : l ≫ glue e s t a b = s := by
  rw [l,glue,Category.assoc,incl,pushout.inr_desc,leftIn,pushout.inl_desc]
@[reassoc] theorem glue_right : r ≫ glue e s t a b = t := pushout.inl_desc _ _ _

end Weight

end
end RSTT.RezkComparison
