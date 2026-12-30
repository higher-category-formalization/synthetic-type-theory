import DirectedUniverse.Action
import UniverseExtension.Univalence

/-!
# The internal statement and its remaining geometric obligation

Both the arrow and function displays are fibrations. Thus the ordinary
internal isEquiv test on the comparison is equivalent to a levelwise
weak equivalence between its total objects.
-/
open CategoryTheory
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Action
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Families.Covariant Transfer.Geometric
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

def both : Hom Vertical.ends intervalObject :=
  ⟨fun t => constAt t,fun _ _ _ => rfl⟩

theorem mono : Mono (map (grow.{u} both)) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro m
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro n
  apply (mono_iff_injective _).mpr
  intro x y h
  exact ULift.ext (congrArg (fun a : ULift.{u} (Transfer.Arrow m.unop.len 1) => a.down 0) h)

def prescribe {X : Double.{0}} (b : Hom X (prod Spaces.{u} Spaces)) :
    Hom (prod X Vertical.ends) Spaces where
  app z := if (show Fin 2 from z.2) = (0 : Fin 2) then (b.app z.1).1 else (b.app z.1).2
  nat i j z := by
    let k : Fin 2 := z.2
    change (if k = 0 then (b.app _).1 else (b.app _).2) = _
    split
    · exact congrArg Prod.fst (b.nat i j z.1)
    · exact congrArg Prod.snd (b.nat i j z.1)

theorem solves {X : Double.{0}} (a : Hom X arrows.{u}) (b : Hom X (prod Spaces.{u} Spaces)) :
    endpoints.comp a = b ↔ (uncurry a).comp (base X both) = prescribe b := by
  constructor
  · intro h
    apply Hom.ext
    rintro m n ⟨x,t⟩
    have e := Hom.at h x
    obtain rfl|rfl := (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) t
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  · intro h
    exact Hom.ext fun x => Prod.ext (Hom.at h (x,(0 : Fin 2))) (Hom.at h (x,(1 : Fin 2)))

theorem arrow_fib : Fib endpoints.{u} := by
  have t : Fib (terminalMap Spaces.{u}) :=
    (isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalObj _).mpr fibrant
  have s := (hornTest _).mpr (@Weights.fib _ _ _ _ both mono _ t)
  apply (hornTest _).mp
  intro m n j a b e
  let i := hornMap m n j
  let y : Hom (prod (rectangle m (n+1)) intervalObject) unitObject.{u+1} := ⟨fun _ => ⟨()⟩,fun _ _ _ => rfl⟩
  let r : Sec (terminalMap Spaces.{u})
      (y.comp (base _ both)) :=
    ⟨prescribe b,rfl⟩
  have h : (Extension.display both (terminalMap Spaces)).comp a =
      (Extension.name (i := both) (a := y) r).comp i := by
    rw [← Extension.name_pull]
    exact (Extension.classify _).mpr ⟨rfl,(solves a (b.comp i)).mp e⟩
  obtain ⟨z,hz,ez⟩ := s m n j a _ h
  exact ⟨z,hz,(solves z b).mpr ((Extension.classify _).mp ez).2⟩

noncomputable def term : Sec Maps.endpoints (codes.{u}.comp (Sec.drop endpoints (.id _))) :=
  ⟨arrToFun.comp (Sec.var endpoints (.id _)).map,
    congrArg codes.comp (Sec.var endpoints (.id _)).lies⟩

def square : Comparison comparison.{u} (Fibers.total term) where
  source := Maps.rebase _ ⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩
  target := ⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩
  comm _ := rfl

abbrev Q := Vertical.paths Maps.endpoints.{u}
abbrev R := Vertical.paths (sum endpoints.{u} Q.q)

theorem function_fib : Valid Q.{u} := Vertical.valid Maps.endpoints_fib

theorem valid : Valid R.{u} := Vertical.valid (sum_fib arrow_fib function_fib.endpoints)

/-- The geometric comparison is precisely the missing proof obligation
for the universal, context-dependent internal predicate. -/
theorem criterion :
    Nonempty (Fibers.equivSection Q term.{u} R) ↔ directedUnivalence.{u} :=
  (Fibers.equiv_iff term arrow_fib function_fib valid).trans
    (weak_size.{u+1,0} square).symm

theorem witness_space (h : directedUnivalence.{u}) : Triv (Fibers.proofs Q term.{u} R) :=
  Fibers.witnesses term arrow_fib function_fib valid ((weak_size.{u+1,0} square).mp h)

end RSTT.Simplicial.DirectedUniverse.Action
