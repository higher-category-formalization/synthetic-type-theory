import DirectedInverse.Functions
import DirectedInverse.Path

/-!
# Comparison after the weighted limit

Any lift with the prescribed input gives the same function up to
vertical homotopy. Apply this to the tautological lift in the weighted
limit in the universal context.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Inverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Families.Covariant Transfer.Geometric
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000


variable {Γ : Double.{u+1}} {a b : Hom Γ Spaces.{u}}
  {m n : ℕ}

def recode {a b : Hom Γ Spaces.{u}} (e : a = b) : Hom (total a) (total b) :=
  ⟨fun z => ⟨z.val,z.property.trans (congrArg tests.inclusion.app
    (Hom.at e z.val.1))⟩,fun _ _ _ => rfl⟩

def expand (a : Hom Γ Spaces.{u}) :
    Hom (total (a.comp (fst Γ Vertical.interval))) (prod (total a) Vertical.interval) where
  app z := (⟨(z.val.1.1,z.val.2),z.property⟩,z.val.1.2)
  nat _ _ _ := rfl

abbrev Marked := Sec.context generic.{u} tests.inclusion

def liftValue (a b : Hom Γ Spaces.{u}) (v : Hom (total a) Marked.{u})
    (hv : pointed.comp v = b.comp (proj a)) : Hom (total a) (total b) :=
  Sec.extend (proj a) ⟨raw.comp v, by
    exact (congrArg (fun d => Hom.comp d v) (Sec.var generic tests.inclusion).lies).trans
      (congrArg tests.inclusion.comp hv)⟩

def package (a b : Hom Γ Spaces.{u}) (v : Hom (total a) Marked.{u})
    (hv : pointed.comp v = b.comp (proj a)) : Hom Γ Action.functions :=
  pack (liftValue a b v hv) rfl

theorem package_eq (s : Hom Γ Action.functions.{u}) (hs : src.comp s = a) (ht : tgt.comp s = b)
    (v : Hom (total a) Marked.{u}) (hv : pointed.comp v = b.comp (proj a))
    (e : raw.comp v =
      (elt (tgt.comp s)).comp ((read s).comp (recode hs.symm))) : package a b v hv = s := by
  refine fun_ext ?_ ?_ ?_
  · exact hs.symm
  · exact ht.symm
  intro k l z y h h'
  exact (congrArg (elt b).app (Hom.at (read_pack (liftValue a b v hv) rfl)
    ⟨(z,y),h⟩)).trans (Hom.at e ⟨(z,y),h⟩)

theorem package_deform {s t : Hom Γ Action.functions.{u}}
    (hs : src.comp s = a) (ht : tgt.comp s = b)
    (hs' : src.comp t = a) (ht' : tgt.comp t = b)
    (k : Hom (prod (total a) Vertical.interval) Marked.{u})
    (hk : pointed.comp k = (b.comp (proj a)).comp (fst _ _))
    (h₀ : raw.comp (k.comp (V.endpoint _ 0)) =
      (elt (tgt.comp s)).comp ((read s).comp (recode hs.symm)))
    (h₁ : raw.comp (k.comp (V.endpoint _ 1)) =
      (elt (tgt.comp t)).comp ((read t).comp (recode hs'.symm))) :
    Nonempty (Deformation s t) := by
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
  exact ⟨v,(endpoint 0).trans (package_eq s hs ht _ _ h₀),
    (endpoint 1).trans (package_eq t hs' ht' _ _ h₁)⟩

theorem compare_lift (s : Hom Γ Action.arrows.{u}) (t : Hom Γ Action.functions.{u})
    (hs : Action.start.comp s = src.comp t) (ht : Action.finish.comp s = tgt.comp t)
    (l : Hom (total (src.comp t)) (Double.power intervalObject Marked.{u}))
    (hl : (postAt intervalObject pointed).comp l = s.comp (proj _))
    (h₀ : (atEnd _ 0).comp l = (decode (src.comp t)).tag)
    (h₁ : (atEnd _ 1).comp l = (decode (tgt.comp t)).tag.comp (read t)) :
    Nonempty (Deformation (Action.comparison.comp s) t) := by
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
  refine package_deform (s := Action.comparison.comp s) (t := t) hs ht rfl rfl ((atEnd _ 1).comp k.run) ?_ ?_ ?_
  · exact (congrArg (fun d => Action.finish.comp ((Sec.drop _ _).comp d)) hk).trans
      (congrArg (fun d => Hom.comp d (fst _ Vertical.interval))
        ((congrArg (fun d => Action.finish.comp ((Sec.drop _ _).comp d)) ea).trans
          (congrArg (fun d => Hom.comp d (proj (src.comp t))) ht)))
  · exact (congrArg (fun d => raw.comp ((atEnd _ 1).comp d)) k.start).trans
      (congrArg (fun d => Hom.comp d (recode hs.symm)) (computes s).symm)
  · exact (congrArg (fun d => raw.comp ((atEnd _ 1).comp d)) k.finish).trans
      (congrArg raw.comp h₁)

theorem right_inverse :
    Nonempty (Deformation (Action.comparison.comp inverse.{u}) (.id _)) :=
  compare_lift inverse (.id _) inverse_start inverse_finish
    (chosenLift universal (read_over _)) (lies _ _) (starts _ _) (finishes _ _)

end
end RSTT.Simplicial.DirectedUniverse.Inverse
