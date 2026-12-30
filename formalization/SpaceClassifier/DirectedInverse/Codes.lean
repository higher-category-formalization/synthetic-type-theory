import DirectedInverse.Path
import DirectedInverse.Functions
import DirectedUniverse.Restriction

/-!
# Equivalences of decoded families induce paths in the space classifier

The trivial fibration of equivalences over their target supplies a
homotopy of codes. No fibrancy assumption on the parameter is needed.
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

def transfer (f : Hom (total a) (total b)) (e : (proj b).comp f = proj a) :
    Comparison f (Maps.total (body f e)) where
  source := canonical a
  target := canonical b
  comm z := Subtype.ext (Prod.ext (Hom.at e z) rfl)

theorem equivalence (f : Hom (total a) (total b)) (e : (proj b).comp f = proj a)
    (h : Levelwise f) : Nonempty (Sec Ordinary.eqv (Ordinary.codes.comp (pair a b))) := by
  let y := Maps.pack (body f e)
  have hw : Levelwise (Maps.total (Maps.read y)) := by
    unfold y
    rw [Maps.read_pack]
    exact (weak_size.{u+1,0} (transfer f e)).mp h
  obtain ⟨s⟩ := (Fibers.equiv_iff (Maps.read y) genericReedy
    VerticalUA.validQ VerticalUA.validR).mpr hw
  let v : Sec (Maps.witness VerticalUA.Q VerticalUA.R) y :=
    ⟨Sec.extend y ⟨s.map,s.lies.trans (Maps.predicate_pull _ y)⟩,rfl⟩
  exact ⟨⟨v.map,rfl⟩⟩

theorem code_path (f : Hom (total a) (total b)) (e : (proj b).comp f = proj a)
    (h : Levelwise f) : Nonempty (Deformation b a) := by
  obtain ⟨v⟩ := equivalence f e h
  let z := Sec.extend (pair a b) v
  let y := Ordinary.toBoth.comp (Ordinary.sectionId.comp b)
  have q : Ordinary.second.comp y = Ordinary.second.comp z := rfl
  have k : (fst _ _).comp (Ordinary.restricted.comp y) = b :=
    cancel ((congrArg (fun d => Hom.comp d (Ordinary.sectionId.comp b)) Ordinary.over).trans
      (congrArg (fun d => Hom.comp d b) Ordinary.source_id.symm))
  obtain ⟨l,_⟩ := Deformation.connect Ordinary.second_triv q
  let s := (fst _ _).comp Ordinary.restricted
  exact ⟨⟨s.comp l.run,(congrArg s.comp l.start).trans k,congrArg s.comp l.finish⟩⟩

def interchange (X : Double) :
    Hom (prod (prod X Vertical.interval) intervalObject)
      (prod (prod X intervalObject) Vertical.interval) :=
  ⟨fun z => ((z.1.1,z.2),z.1.2),fun _ _ _ => rfl⟩

theorem arrow_path {s t : Hom Γ Action.arrows.{u}}
    (f : Hom (total (uncurry s)) (total (uncurry t)))
    (e : (proj (uncurry t)).comp f = proj (uncurry s)) (h : Levelwise f) :
    Nonempty (Deformation t s) := by
  obtain ⟨l⟩ := code_path f e h
  let g := l.run.comp (interchange Γ)
  exact ⟨⟨curry g, (curry_pre _ g).symm.trans
    ((congrArg curry l.start).trans (curry_uncurry t)),
    (curry_pre _ g).symm.trans ((congrArg curry l.finish).trans (curry_uncurry s))⟩⟩

end
end RSTT.Simplicial.DirectedUniverse.Inverse
