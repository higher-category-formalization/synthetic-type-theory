import DirectedTriangle.Lift

/-! The comparison homotopy holds over the endpoint codes throughout.
This strengthens the comparison lemma from DirectedInverse.Right. -/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Triangle
open Transfer Transfer.Double Families Families.Universe
open Transfer.Reedy hiding decode
open Split hiding proj
open UniverseExtension Families.Covariant Transfer.Geometric Inverse
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096


namespace Based
variable {Γ : Double.{u+1}} {a b : Hom Γ Spaces.{u}}

abbrev endpoints := Sec.drop Maps.endpoints Action.codes.{u}

def Relative (s t : Hom Γ Action.functions.{u}) : Prop :=
  ∃ h : Deformation s t, endpoints.comp h.run = (endpoints.comp s).comp (fst _ Vertical.interval)

theorem deform {s t : Hom Γ Action.functions.{u}}
    (hs : src.comp s = a) (ht : tgt.comp s = b)
    (hs' : src.comp t = a) (ht' : tgt.comp t = b)
    (k : Hom (prod (total a) Vertical.interval) Marked.{u})
    (hk : pointed.comp k = (b.comp (proj a)).comp (fst _ _))
    (h₀ : raw.comp (k.comp (V.endpoint _ 0)) =
      (elt (tgt.comp s)).comp ((read s).comp (recode hs.symm)))
    (h₁ : raw.comp (k.comp (V.endpoint _ 1)) =
      (elt (tgt.comp t)).comp ((read t).comp (recode hs'.symm))) :
    Relative s t := by
  let r := fst Γ Vertical.interval
  let v := package (a.comp r) (b.comp r) (k.comp (expand a))
    (congrArg (fun d => Hom.comp d (expand a)) hk)
  have endpoint (j : Fin 2) :
      v.comp (V.endpoint Γ j) = package a b (k.comp (V.endpoint _ j))
        (congrArg (fun d => Hom.comp d (V.endpoint _ j)) hk) := by
    apply fun_ext
    · rfl
    · rfl
    intro m n z x e e'
    have p := read_pack (liftValue (a.comp r) (b.comp r) (k.comp (expand a))
      (congrArg (fun d => Hom.comp d (expand a)) hk)) rfl
    have q := read_pack (liftValue a b (k.comp (V.endpoint _ j))
      (congrArg (fun d => Hom.comp d (V.endpoint _ j)) hk)) rfl
    exact (congrArg (elt (b.comp r)).app (Hom.at p ⟨((V.endpoint Γ j).app z,x),e⟩)).trans
      (congrArg (elt b).app (Hom.at q ⟨(z,x),e'⟩)).symm
  exact ⟨⟨v,(endpoint 0).trans (package_eq s hs ht _ _ h₀),
    (endpoint 1).trans (package_eq t hs' ht' _ _ h₁)⟩,
    Hom.ext fun z => Prod.ext (Hom.at hs.symm z.1) (Hom.at ht.symm z.1)⟩

theorem compare (s : Hom Γ Action.arrows.{u}) (t : Hom Γ Action.functions.{u})
    (hs : Action.start.comp s = src.comp t) (ht : Action.finish.comp s = tgt.comp t)
    (l : Hom (total (src.comp t)) (Double.power intervalObject Marked.{u}))
    (hl : (postAt intervalObject pointed).comp l = s.comp (proj _))
    (h₀ : (atEnd _ 0).comp l = (decode (src.comp t)).tag)
    (h₁ : (atEnd _ 1).comp l = (decode (tgt.comp t)).tag.comp (read t)) :
    Relative (Action.comparison.comp s) t := by
  let i := (input s).comp (recode hs.symm)
  have e : Action.arrowsToInputs.comp l = i := by
    apply Hom.ext
    intro m n z
    exact Subtype.ext (Prod.ext (Hom.at hl z) (Subtype.ext (Prod.ext
      ((congrArg (fun y => pointed.app y) (Hom.at h₀ z)).trans
        (Hom.at (congrArg (fun g => Hom.comp g (proj (src.comp t))) hs.symm) z))
      (congrArg raw.app (Hom.at h₀ z)))))
  have ea : Action.arrowsToInputs.comp (Action.chosen.comp i) = i :=
    congrArg (fun d => Hom.comp d i) Action.chosen_lies
  obtain ⟨k,hk⟩ := Deformation.connect Action.trivial (ea.trans e.symm)
  refine deform (s := Action.comparison.comp s) (t := t) hs ht rfl rfl ((atEnd _ 1).comp k.run) ?_ ?_ ?_
  · exact (congrArg (fun d => Action.finish.comp ((Sec.drop _ _).comp d)) hk).trans
      (congrArg (fun d => Hom.comp d (fst _ Vertical.interval))
        ((congrArg (fun d => Action.finish.comp ((Sec.drop _ _).comp d)) ea).trans
          (congrArg (fun d => Hom.comp d (proj (src.comp t))) ht)))
  · exact (congrArg (fun d => raw.comp ((atEnd _ 1).comp d)) k.start).trans
      (congrArg (fun d => Hom.comp d (recode hs.symm)) (computes s).symm)
  · exact (congrArg (fun d => raw.comp ((atEnd _ 1).comp d)) k.finish).trans
      (congrArg Inverse.raw.comp h₁)

end Based

end
end RSTT.Simplicial.DirectedUniverse.Triangle
