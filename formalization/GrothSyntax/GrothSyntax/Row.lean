import GrothSyntax.Maps
import SpaceBridge.Equivalence

/-!
Read the same functions through the chosen external decoded displays.
Every strict map of the row-zero families over a Reedy fibrant parameter
extends to such a function.
-/
open CategoryTheory Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial

namespace RSTT.Simplicial.Split.Groth.Row
open Transfer Transfer.Double Families Transfer.Reedy DirectedUniverse
open SpaceBridge External.Native Morphism
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {W : Double.{u+1}} (a b c : Hom W Spaces.{u})

/-- Interpret a coded family in the split model and compare its total
object to the one used by the external geometry. -/
abbrev chart : Double.Equiv (Inverse.total a) (A universeInput a).total :=
  (Inverse.decode a).comparison

abbrev Maps := body universeInput a b
variable (f : Maps a b)

def onTotal : Hom (Inverse.total a) (Inverse.total b) :=
  (chart b).inv.comp ((displayMap universeInput a b f).comp (chart a).hom)

theorem over :
    (Inverse.proj b).comp (onTotal a b f) = Inverse.proj a := rfl

def morphism : decoded a ⟶ decoded b :=
  Over.homMk (map (onTotal a b f)) (congrArg map (over a b f))

def toRow : genericAt (rowZero.map (map a)) ⟶ genericAt (rowZero.map (map b)) :=
  (asFiber a).inv ≫ (Over.post rowZero).map (morphism a b f) ≫ (asFiber b).hom

theorem chart_comm :
    (chart b).hom.comp (onTotal a b f) =
      (displayMap universeInput a b f).comp (chart a).hom :=
  Hom.ext fun _ => (chart b).right _

theorem identity :
    morphism a a (Morphism.identity universeInput a) = 𝟙 (decoded a) := by
  apply Over.OverMorphism.ext
  have h : onTotal a a (Morphism.identity universeInput a) = Hom.id _ :=
    Hom.ext fun x => (chart a).left x
  exact congrArg map h

theorem comp (g : Maps b c) :
    morphism a c (compose universeInput a b c f g) = morphism a b f ≫ morphism b c g := by
  apply Over.OverMorphism.ext
  have h : onTotal a c (compose universeInput a b c f g) =
      (onTotal b c g).comp (onTotal a b f) :=
    congrArg ((chart c).inv.comp (displayMap universeInput b c g)).comp (chart_comm a b f).symm
  exact congrArg map h

theorem rowIdentity :
    toRow a a (Morphism.identity universeInput a) = 𝟙 _ := by
  rw [toRow,identity]
  erw [(Over.post rowZero).map_id (decoded a), Category.id_comp, Iso.inv_hom_id]

theorem rowComp (g : Maps b c) :
    toRow a c (compose universeInput a b c f g) = toRow a b f ≫ toRow b c g := by
  simp only [toRow,comp,Functor.map_comp,Category.assoc,Iso.hom_inv_id_assoc]

/-- Recover the precise body of a function from the external map. -/
def ofMap (k : decoded a ⟶ decoded b) : Maps a b := by
  let l := External.Native.read k.left
  have e : (Inverse.proj b).comp l = Inverse.proj a := by
    apply Hom.ext
    intro m n x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app k.w (op ⦋m⦌)) (op ⦋n⦌)) x
  exact ⟨(Inverse.decode b).tag.comp (l.comp (chart a).inv),
    congrArg (fun r : Hom (Inverse.total a) W => b.comp (r.comp (chart a).inv)) e⟩

theorem recovers (k : decoded a ⟶ decoded b) :
    morphism a b (ofMap a b k) = k := by
  let l := External.Native.read k.left
  have e : onTotal a b (ofMap a b k) = l := by
    apply Hom.ext
    intro m n x
    apply (Inverse.decode b).ext
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (NatTrans.congr_app k.w (op ⦋m⦌)) (op ⦋n⦌)) x).symm
    · have q := Hom.at (chart_comm a b (ofMap a b k)) x
      exact (congrArg (fun z => z.val.2) q).trans
        (congrArg ((Inverse.decode b).tag.comp l).app ((chart a).left x))
  exact Over.OverMorphism.ext ((congrArg map e).trans (External.Native.read_map _))

theorem readsBack : ofMap a b (morphism a b f) = f := by
  apply Sec.ext
  apply Hom.ext
  intro m n z
  have h := congrArg (fun w => w.val.2) (Hom.at (chart_comm a b f) ((chart a).inv.app z))
  exact h.trans (congrArg f.map.app ((chart a).right z))

def functionEquiv : (arrow universeInput a b).Value ≃ (decoded a ⟶ decoded b) :=
  (classify universeInput a b).symm.trans
    ⟨morphism a b,ofMap a b,readsBack a b,recovers a b⟩

/-- Strict surjectivity of the map of hom-sets via the chosen charts.
This conclusion has no injectivity or mapping-space hypothesis. -/
theorem full (h : IsReedyFibrant (obj W))
    (k : genericAt (rowZero.map (map a)) ⟶ genericAt (rowZero.map (map b))) :
    ∃ f : Maps a b, toRow a b f = k := by
  obtain ⟨g,r⟩ := liftBetween a b h ((asFiber a).hom ≫ k ≫ (asFiber b).inv)
  refine ⟨ofMap a b g,?_⟩
  rw [toRow,recovers,r]
  simp

theorem represented (h : IsReedyFibrant (obj W))
    (k : genericAt (rowZero.map (map a)) ⟶ genericAt (rowZero.map (map b))) :
    ∃ s : (arrow universeInput a b).Value,
      toRow a b ((classify universeInput a b).symm s) = k := by
  obtain ⟨f,rfl⟩ := full a b h k
  exact ⟨classify universeInput a b f, by rw [Equiv.symm_apply_apply]⟩

end
end RSTT.Simplicial.Split.Groth.Row
