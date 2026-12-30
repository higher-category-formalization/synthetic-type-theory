import DirectedUniverse.Inclusion
import UniverseExtension.VerticalUnivalence

/-!
# The family supported at the initial vertex

A Reedy fibration over the horizontal interval for which the required
forward transport cannot exist. Both endpoint codes lie in the left
classifier. The arrow between them in the ordinary universe does not.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Transfer.Geometric
set_option backward.isDefEq.respectTransparency false

namespace Obstruction

def vertex (i : Fin 2) : Hom Families.one intervalObject :=
  ⟨fun _ => constAt i,fun _ _ _ => rfl⟩

abbrev p := vertex 0

theorem horns_at (i : Fin 2) : HornTest (vertex i) := by
  intro m n j a b h
  refine ⟨unique _,rfl,Hom.ext ?_⟩
  intro k l z
  let c : Transfer.Arrow 0 (n+1) := constAt j
  obtain ⟨w,hw⟩ : ∃ w : Fin (n+2), w ≠ j := by
    by_cases e : j = 0
    · exact ⟨1,by rw [e]; intro t; exact (by decide : (1 : Nat) ≠ 0) (congrArg Fin.val t)⟩
    · exact ⟨0,Ne.symm e⟩
  let t : (hornWall m n j).level m 0 :=
    ⟨(.id _,c),.inr ⟨w,hw,fun _ => hw.symm⟩⟩
  have e : constAt (m := m) i = b.app (top m (n+1)) :=
    (Hom.at h t).trans (b.nat (.id _) c (top m (n+1)))
  exact (congrArg (intervalObject.pull z.1 z.2) e).trans
    (b.nat z.1 z.2 (top m (n+1))).symm

theorem horn : HornTest p := horns_at 0

theorem fib : Fib p := (hornTest p).mp horn

theorem fails : ¬ tests.Pass p := by
  intro h
  let y : Hom (rectangle 1 0) intervalObject := ⟨fun z => z.1, fun _ _ _ => rfl⟩
  have e : p.comp (unique _) = y.comp (faceMap 1 0) := by
    apply Hom.ext
    intro m n z
    obtain e|⟨k,e⟩ := z.property
    · exact Transfer.Arrow.ext (fun i => (e i).symm)
    · exact False.elim (e 0 ((show ∀ a b : Fin 1, a = b by decide) _ _))
  obtain ⟨c,_,hc⟩ := h (.inr (1,0)) (unique _) y e
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun f : Transfer.Arrow 1 1 => f 1)
    (Hom.at hc (top 1 0)))

def code := (horns.classify (direct p) ((horns_iff _).mpr horn)).name

theorem endpoints (i : Fin 2) :
    ∃ b : Hom Families.one Spaces.{0}, embed.comp b = code.comp (vertex i) := by
  apply (factors _).mp
  let f := pullback generic (horns.inclusion.comp (code.comp (vertex i)))
  let g := (direct p).classification
  rintro (j|⟨m,n⟩)
  · exact horns.pull (f.factor horns.inclusion (code.comp (vertex i)) rfl)
      horns.generic_pass j
  · change Lifts (faceMap m n) _
    apply (lifts_iff _ _).mpr
    intro a
    apply (f.extendsOver a _).mpr
    apply (g.extendsOver ((vertex i).comp a) _).mp
    intro s
    let z : (face m n).level 0 0 := ⟨(constAt 0,constAt 0),.inl (fun _ => rfl)⟩
    have e : (0 : Fin 2) = i :=
      congrArg (fun x : Transfer.Arrow 0 1 => x 0) (Hom.at s.lies z)
    subst i
    exact ⟨⟨unique _,rfl⟩,rfl⟩

theorem no_arrow : ¬ ∃ b : Hom intervalObject Spaces.{0}, embed.comp b = code := by
  rintro ⟨b,hb⟩
  have e : (direct p).classification.name = tests.inclusion.comp b :=
    congrArg horns.inclusion.comp hb.symm
  exact fails (tests.pull ((direct p).classification.factor tests.inclusion b e)
    tests.generic_pass)

/-- Ordinary univalence and the failure of forward transport for the whole
ordinary universe are simultaneously witnessed in the same construction. -/
theorem separates :
    Nonempty (Fibers.equivSection VerticalUA.Q VerticalUA.uaMap.{0} VerticalUA.postPaths) ∧
      ¬ IsReedyLeftFibration (map Codes.d.{0}) :=
  ⟨⟨VerticalUA.ua⟩,fun h => fails (tests.pull
    (horns.classify (direct p) ((horns_iff _).mpr horn)) ((test_iff _).mpr h))⟩

end Obstruction
end RSTT.Simplicial.DirectedUniverse
