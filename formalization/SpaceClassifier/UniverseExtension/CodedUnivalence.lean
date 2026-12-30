import UniverseExtension.VerticalUnivalence

/-!
Univalence when based J runs directly at the classified motive. Changing
a display by classification changes the chosen lift. The two-out-of-three
argument below applies to every comparison over the same pair of codes.
-/
open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.UniverseExtension.CodedUA
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split Maps
universe u
noncomputable section
set_option maxHeartbeats 600000

def secondComparison {D V Z W : Double.{u+1}} (p : Hom D V) (e : Double.Equiv Z V)
    (r : Hom V W) : Comparison (r.comp p) ((r.comp e.hom).comp (Sec.drop p e.hom)) where
  source := Maps.rebase p e
  target := ⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩
  comm z := congrArg r.app (e.right (p.app z)).symm

section
variable (Q : Paths family.{u}) (R : Paths (sum family Q.q)) (P : Paths universeDisplay.{u})
  (v : Valid Q) (w : Valid R) (h : Valid P)

/- Compare both projections to the second code. -/
include v w h in
theorem any_weak (f : Sec (equivalences Q R) (flatten.comp (Sec.drop P.q (.id _)))) :
    Levelwise (Fibers.total f) := by
  obtain ⟨M,c⟩ := compatible.{u+1}
  let _ := M
  have s : Reedy.map P.r ≫ Reedy.map P.source = 𝟙 _ := congrArg Reedy.map P.src
  have t : Reedy.map P.r ≫ Reedy.map P.target = 𝟙 _ := congrArg Reedy.map P.tgt
  have : WeakEquivalence (Reedy.map P.source) :=
    ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr h.based)).2
  have : WeakEquivalence (Reedy.map P.r) := weakEquivalence_of_postcomp_of_fac s
  have : WeakEquivalence (Reedy.map P.target) := weakEquivalence_of_precomp_of_fac t
  have : WeakEquivalence (Reedy.map (right.comp (equivalences Q R))) :=
    ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr (second_trivial Q R v w))).2
  have project {D V Z W : Double.{u+1}} (p : Hom D V) (e : Double.Equiv Z V)
      (r : Hom V W) (hr : WeakEquivalence (Reedy.map (r.comp p))) :
      WeakEquivalence (Reedy.map ((r.comp e.hom).comp (Sec.drop p e.hom))) := by
    rw [weakEquivalence_iff,c.weak]
    exact (weak_size.{u+1,0} (secondComparison p e r)).mp
      (show Weak (r.comp p) by unfold Weak; rw [← c.weak]; exact mem_weakEquivalences _)
  have z := project P.q ⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩ (right.comp flatten)
    (inferInstanceAs (WeakEquivalence (Reedy.map P.target)))
  have y := project (equivalences Q R) flattenIso right inferInstance
  unfold Levelwise
  rw [← c.weak,← weakEquivalence_iff]
  let snd := (right.comp flatten).comp (Sec.drop (equivalences Q R) flatten)
  have : WeakEquivalence (Reedy.map snd) := y
  have : WeakEquivalence (Reedy.map ((right.comp flatten).comp (Sec.drop P.q (.id _)))) := z
  have eq : Reedy.map (Fibers.total f) ≫ Reedy.map snd =
      Reedy.map ((right.comp flatten).comp (Sec.drop P.q (.id _))) := rfl
  exact weakEquivalence_of_postcomp_of_fac eq

variable (F : Classification (equivalences Q R) family)
include v w h in
theorem classified_weak
    (f : Sec family ((F.name.comp flatten).comp (Sec.drop P.q (.id _)))) :
    Levelwise (Fibers.total f) := by
  let s := F.decode (a := flatten.comp (Sec.drop P.q (.id _))) f
  have e : F.encode s = f := F.eta _
  have l := VerticalUA.Classified.weak F s (any_weak Q R P v w h s)
  exact (congrArg (fun t : Sec family ((F.name.comp flatten).comp (Sec.drop P.q (.id _))) =>
    Levelwise (Fibers.total t)) e).mp l

variable (j : P.Solution family) (e : Sec (witness Q R) Maps.identity)

def codedMotive := F.name.comp (motive P)

def comparison :=
  (Paths.eliminate j (a := .id _) (b := codedMotive Q R P F)
    (F.encode (datum Q R P e))).map.comp (allPaths P)

theorem beta :
    (comparison Q R P F j e).comp P.r = F.tag.comp e.map := by
  have a : (allPaths P).comp P.r = P.reflAt (.id _) :=
    Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at P.src z) rfl)
  let b := F.encode (datum Q R P e)
  let t := Paths.eliminate j (a := .id _) (b := codedMotive Q R P F) b
  exact (congrArg t.map.comp a).trans
    (congrArg Sec.map (Paths.beta j (a := .id _) (b := codedMotive Q R P F) b))

def codedTerm :
    Sec family ((F.name.comp flatten).comp (Sec.drop P.q (.id _))) := by
  let b := F.encode (datum Q R P e)
  let t := Paths.eliminate j (a := .id _) (b := codedMotive Q R P F) b
  have eq : family.comp (comparison Q R P F j e) = (F.name.comp flatten).comp P.q :=
    congrArg (fun f => Hom.comp f (allPaths P)) t.lies
  exact ⟨(comparison Q R P F j e).comp (Sec.var P.q (.id _)).map,
    (congrArg (fun f => Hom.comp f (Sec.var P.q (.id _)).map) eq).trans
      (congrArg (F.name.comp flatten).comp (Sec.var P.q (.id _)).lies)⟩
end

open VerticalUA
def codedJ : P.Solution family.{u} := validP.solution genericReedy
abbrev idToEquiv := codedTerm Q.{u} R P equivClass codedJ e

theorem idToEquiv_weak : Levelwise (Fibers.total idToEquiv.{u}) :=
  classified_weak Q R P validQ validR validP equivClass idToEquiv

def ua : Fibers.equivSection Q idToEquiv.{u} postPaths :=
  Classical.choice ((Fibers.equiv_iff idToEquiv validP.endpoints validQ postValid).mpr
    idToEquiv_weak)

end
end RSTT.Simplicial.UniverseExtension.CodedUA
