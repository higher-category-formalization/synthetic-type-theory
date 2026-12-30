import ReedyModel.Parameter.Arrows

/-!
# Uniqueness up to a path of the two witnesses of 5.5

When a predicate is inhabited, its projection is trivial. Require the
same after any base change. This property passes through all the
dependent products in the statement. It applies to the two implications
even when neither of their domains has a global section.
-/
namespace RSTT.Simplicial.Split.Parameter.Pasting
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
variable {X E : Double.{u}}

def LocalProp (A : TypeOver X) : Prop :=
  ∀ {W : Double.{u}} (g : Hom W X), Nonempty (A.pull g).Value → Triv (A.pull g).projection

namespace LocalProp

theorem contraction (A : TypeOver X) : LocalProp (contract A) := by
  intro W g
  rw [contract_eq,← TypeOver.contractible_pull]
  exact fun v => contr_trivial (paths_valid A.d) ((Telescope.contractible _).mp v)

theorem pi (A : TypeOver X) (C : TypeOver A.total) (h : LocalProp C) :
    LocalProp (TypeOver.pi A C) := by
  intro W g
  rw [← TypeOver.pi_pull]
  intro s
  exact pi_trivial (h _ ((Telescope.forallAt _ _).mp s))

theorem pre {W : Double.{u}} {A : TypeOver X} (h : LocalProp A) (g : Hom W X) :
    LocalProp (A.pull g) := fun f => h (g.comp f)

theorem implies (A B : TypeOver X) (h : LocalProp B) : LocalProp (arrow A B) :=
  pi A _ (h.pre A.projection)

theorem contractible {A : TypeOver X} (h : LocalProp A) (s : A.Value) :
    Nonempty (contract A).Value :=
  (Telescope.contractible A).mpr (h (.id _) ⟨s⟩)

set_option backward.isDefEq.respectTransparency false in
theorem path {A : TypeOver X} (h : LocalProp A) (s t : A.Value) :
    Nonempty (TypeOver.identity A s t).Value := by
  let Q := (paths A.d).changeBase A.name
  have v : Valid Q := Paths.changeBase_valid _ _ (paths_valid A.d)
  have r := path_trivial v (h (.id _) ⟨s⟩)
  let k : Hom X (diagonals A.projection) :=
    Split.endpoints (p := A.projection) (a := .id X) ⟨graph s,rfl⟩ ⟨graph t,rfl⟩
  let D : Display admissible.{u} := ⟨_,_,Q.q,v.endpoints⟩
  obtain ⟨l,_,e,_,_⟩ := (Split.criterion v.endpoints (paths_valid D)).mp r
  let a := Paths.pairsOver A.d.p A.name
  let f := (Sec.var (paths A.d).q a).map
  exact ⟨⟨f.comp (l.comp k), (congrArg (fun w => Hom.comp w (l.comp k))
    (Sec.var (paths A.d).q a).lies).trans
    (congrArg (fun w => a.comp (Hom.comp w k)) e)⟩⟩

end LocalProp

variable (h : IsReedyFibrant (obj E))

theorem leftProp : LocalProp (isSegal h) :=
  LocalProp.pi _ _ (LocalProp.pi _ _ (LocalProp.pi _ _ (LocalProp.pi _ _
    (LocalProp.pi _ _ (LocalProp.contraction (composites h))))))

theorem rightProp : LocalProp (restrictionTest h) :=
  LocalProp.pi _ _ (LocalProp.contraction _)

theorem toPath (s : (arrow (isSegal h) (restrictionTest h)).Value) :
    Nonempty (TypeOver.identity (arrow (isSegal h) (restrictionTest h))
      (toRestriction h) s).Value :=
  LocalProp.path (LocalProp.implies (isSegal h) _ (rightProp h)) _ _

theorem fromPath (s : (arrow (restrictionTest h) (isSegal h)).Value) :
    Nonempty (TypeOver.identity (arrow (restrictionTest h) (isSegal h))
      (fromRestriction h) s).Value :=
  LocalProp.path (LocalProp.implies (restrictionTest h) _ (leftProp h)) _ _

end
end RSTT.Simplicial.Split.Parameter.Pasting
