import ModalCodes.Products
import ReedyModel.Restriction

/-!
# Horizontal constant replacement need not preserve Reedy fibrancy

The parameter argument and the internal fibrant interpretation of a
modality are separate problems. Even the codiscrete bisimplicial set
on two vertices exhibits the obstruction.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.OpenCodes
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension RSTT.Simplicial.DirectedUniverse.Modal.Opposite
universe u v w
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

namespace Geometry.Obstruction
open Transfer.Geometric

/-- A bisimplex has one freely chosen label at each vertex. -/
def labels : Double.{0} where
  level m n := Fin (m+1) → Fin (n+1) → Fin 2
  pull a b x i j := x (a i) (b j)
  id _ := rfl
  comp _ _ _ _ _ := rfl

variable {m n : Nat} {k : Fin (n+2)}

private def vertexIn (f : Hom (hornWall m n k) labels)
    (i : Fin (m+1)) (j : Fin (n+2)) : Fin 2 := by
  classical
  exact if h : misses (Transfer.Arrow.vertex i) ∨
      (Weighted.hornPart k).test (Transfer.Arrow.vertex j) then
    f.app (m := 0) (n := 0) ⟨(.vertex i,.vertex j),h⟩ 0 0
  else 0

private def fill (f : Hom (hornWall m n k) labels) : Hom (rectangle m (n+1)) labels where
  app z i j := vertexIn f (z.1.fn i) (z.2.fn j)
  nat _ _ _ := rfl

private theorem extendsWall (f : Hom (hornWall m n k) labels) :
    (fill f).comp (hornMap m n k) = f := by
  apply Hom.ext
  intro p q z
  funext i j
  let w := (hornWall m n k).pull (.vertex i) (.vertex j) z
  change vertexIn f (z.val.1 i) (z.val.2 j) = _
  unfold vertexIn
  split
  · exact congrArg (fun r : labels.level 0 0 => r 0 0) (f.nat (.vertex i) (.vertex j) z)
  · next h => exact (h w.property).elim

theorem fibrant : IsReedyFibrant (obj labels) := by
  apply (isReedyFibration_iff_isReedyFibrant_of_isTerminal
    Split.Restriction.terminalObject (map (Split.forget labels))).mp
  apply (hornTest _).mp
  intro m n j f g _
  exact ⟨fill f,extendsWall f,Hom.ext fun _ => rfl⟩

/-- Over the left horizontal vertex keep a vertical edge constant.
Over the right horizontal vertex use its two distinct endpoints. -/
private def partialLabel : Hom (hornWall 1 0 0) (flat labels) where
  app z _ j := if z.val.1 0 = 0 then 0 else z.val.2 j
  nat := by
    intro p q m n a b z
    funext i j
    change (if z.val.1 (a 0) = 0 then 0 else z.val.2 (b j)) =
      (if z.val.1 0 = 0 then 0 else z.val.2 (b j))
    rcases z.property with ⟨v,hv⟩ | ⟨v,hv,hm⟩
    · have hc : z.val.1 (a 0) = z.val.1 0 :=
        (by decide : ∀ x y z : Fin 2, x ≠ z → y ≠ z → x = y) _ _ _ (hv _) (hv _)
      rw [hc]
    · have hc : z.val.2 (b j) = 0 :=
        (by decide : ∀ x v : Fin 2, v ≠ 0 → x ≠ v → x = 0) _ _ hv (hm _)
      simp only [hc, ite_self]

private def left : (hornWall 1 0 0).level 0 1 :=
  ⟨(.vertex 0,.id 1),.inl ⟨1,fun _ => by decide +revert⟩⟩

private def right : (hornWall 1 0 0).level 0 1 :=
  ⟨(.vertex 1,.id 1),.inl ⟨0,fun _ => by decide +revert⟩⟩

private theorem impossible (f : Hom (rectangle 1 1) (flat labels))
    (h : f.comp (hornMap 1 0 0) = partialLabel) : False := by
  have eq : partialLabel.app left = partialLabel.app right :=
    (Hom.at h left).symm.trans
      ((f.nat (.vertex 0) (.id 1) (top 1 1)).trans
        ((f.nat (.vertex 1) (.id 1) (top 1 1)).symm.trans (Hom.at h right)))
  exact (by decide : (0 : Fin 2) ≠ 1)
    (congrArg (fun z : labels.level 0 1 => z 0 1) eq)

theorem flat_not_fibrant : ¬ IsReedyFibrant (obj (flat labels)) := by
  intro h
  obtain ⟨f,e,_⟩ := (hornTest _).mpr (Split.Restriction.constant_fib h)
    1 0 0 partialLabel (Split.forget _) (Hom.ext fun _ => rfl)
  exact impossible f e

end Geometry.Obstruction

end
end RSTT.Simplicial.DirectedUniverse.Modal.OpenCodes
