import UniverseExtension.Probe
import UniverseExtension.SizeWeak
import UniverseExtension.CodedEquivalence

/-! The map classifier and equivalence extension on classified maps. -/
open CategoryTheory
namespace RSTT.Simplicial.UniverseExtension.Maps
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Decode
universe u
variable {A B : Double.{u}}

/-- A mono with a fixed larger target code. Extend an actual map into
the map classifier, retaining the exact classifying map on the boundary. -/
theorem extend_map (i : Hom A B) [Mono (Reedy.map i)] (im : Image i)
    (t : Hom A Object.{u}) (b : Hom B U.{u}) (ht : b.comp i = target.comp t)
    (w : Weak (action (read t))) :
    ∃ s : Hom B Object.{u}, s.comp i = t ∧ target.comp s = b ∧ Weak (action (read s)) := by
  let f := action (read t)
  let g := (Decode.square i ht).hom.comp f
  let e : Comparison f g := ⟨⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩,
    Decode.square i ht,fun _ => rfl⟩
  obtain ⟨d,hd,v,hv,h,k⟩ := extend_coded i im (source.comp t) b g
    ((weak_size.{u,0} e).mp w) (action_over (read t))
  let s := pack (encode v h)
  have eq : action (read s) = v :=
    (congrArg action (read_pack (encode v h))).trans (encode_eq v h)
  refine ⟨s,ext_action i (s := s) (t := t) hd ht ?_,rfl,?_⟩
  · intro m n x
    change (value b).app ((action (read s)).app ((along i hd).app x)) = _
    rw [eq]
    exact (congrArg (value b).app (Hom.at k x)).trans (Hom.at (along_value i ht) (f.app x))
  · exact (congrArg Weak eq).mpr hv

theorem endpoints_fib : Split.Fib endpoints.{u} :=
  Split.dependent_fib (pull_fibration _ _ genericReedy) (pull_fibration _ _ genericReedy)

end RSTT.Simplicial.UniverseExtension.Maps
