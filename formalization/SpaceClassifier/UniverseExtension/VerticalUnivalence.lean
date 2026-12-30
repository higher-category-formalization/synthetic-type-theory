import UniverseExtension.CodedJ

/-! Univalence for the same vertical paths that classify small identity
types. The space of equivalences between decoded fibers is also small.
The identity type of *codes* remains at the ambient level. -/
namespace RSTT.Simplicial.UniverseExtension.VerticalUA
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open Maps
universe u
noncomputable section
set_option maxHeartbeats 900000

abbrev Q := Vertical.paths family.{u}
abbrev R := Vertical.paths (sum family.{u} Q.q)
abbrev P := Vertical.paths universeDisplay.{u}
abbrev T := Vertical.paths (equivalences Q.{u} R)
abbrev S := Vertical.paths (sum P.{u}.q T.q)

theorem validQ : Valid Q.{u} := Vertical.valid genericReedy
theorem validR : Valid R.{u} := Vertical.valid (sum_fib genericReedy validQ.endpoints)
theorem validP : Valid P.{u} := Vertical.valid universe_fib
theorem validT : Valid T.{u} := Vertical.valid (equivalences_fib _ _ validQ validR)
theorem validS : Valid S.{u} := Vertical.valid (sum_fib validP.endpoints validT.endpoints)

def smallFibers : Presentation.{u} (sum family.{u} Q.q) :=
  Small.sigma horns.smallFamily (Vertical.small horns.smallFamily)

def smallPredicate : Presentation.{u} R.{u}.predicate :=
  Small.sigma smallFibers (Small.pi smallFibers (Vertical.small smallFibers))

def smallWitness : Presentation.{u} (witness Q.{u} R) :=
  (pullback _ _).present (Small.pi horns.smallFamily smallPredicate)

def smallMaps : Presentation.{u} Maps.endpoints.{u} :=
  Small.product ((pullback _ _).present horns.smallFamily)
    ((pullback _ _).present horns.smallFamily)

def smallEquiv : Presentation.{u} (equivalences Q.{u} R) :=
  smallWitness.compose smallMaps

def equivClass : Classification (equivalences Q.{u} R) family :=
  Codes.classify smallEquiv (equivalences_fib _ _ validQ validR)

def j : P.Solution (equivalences Q.{u} R) :=
  validP.solution (equivalences_fib _ _ validQ validR)

def e : Sec (witness Q.{u} R) Maps.identity :=
  Classical.choice (id_witness Q R validQ validR)

/-- The five displays in the previous experiment can all be chosen
as the explicit slice cotensors. -/
def univalent : Univalent.{u} :=
  ⟨Q,R,P,T,S,validQ,validR,validP,validT,validS,j,e,
    Classical.choice (univalence Q R P j e validQ validR validP validT validS)⟩

namespace Classified

variable {A B C D E : Double.{u+1}} {p : Hom E B} {q : Hom D C}
  {a : Hom A B} {b : Hom A C} (F : Classification q family)
  (f : Sec q (b.comp (Sec.drop p a)))

def totalComparison :
    Comparison (Fibers.total f) (Fibers.total (p := p) (a := a) (b := F.name.comp b) (F.encode f)) where
  source := ⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩
  target := {
    hom := Codes.Change.pack F b
    inv := Codes.Change.unpack F b
    left := Hom.at (Codes.Change.unpack_pack F b)
    right := Hom.at (Codes.Change.pack_unpack F b) }
  comm _ := rfl

theorem weak (h : Levelwise (Fibers.total f)) :
    Levelwise (Fibers.total (p := p) (a := a) (b := F.name.comp b) (F.encode f)) :=
  (weak_size.{u+1,0} (totalComparison F f)).mp h

variable (Q : Paths family.{u}) (R : Paths (sum family Q.q)) (P : Paths universeDisplay.{u})
  (j : P.Solution (equivalences Q R)) (e : Sec (witness Q R) Maps.identity)
  (G : Classification (equivalences Q R) family)

def encode : Sec family ((G.name.comp flatten).comp (Sec.drop P.q (.id _))) :=
  G.encode (term Q R P j e)

theorem beta :
    (encode Q R P j e G).map.comp (Sec.extend (P.q.comp P.r) ⟨P.r, rfl⟩) =
      G.tag.comp e.map :=
  congrArg G.tag.comp (idToEquiv_beta Q R P j e)

theorem geometric (v : Valid Q) (w : Valid R) (h : Valid P) :
    Levelwise (Fibers.total (encode Q R P j e G)) :=
  weak G (term Q R P j e) (term_weak Q R P j e v w h)

end Classified

abbrev equivCode := equivClass.{u}.name.comp flatten

/-- The map into the classified equivalence type. -/
abbrev uaMap := Classified.encode Q.{u} R P j e equivClass

theorem ua_beta :
    uaMap.{u}.map.comp (Sec.extend (P.q.comp P.r) ⟨P.r, rfl⟩) = equivClass.tag.comp e.map :=
  Classified.beta Q R P j e equivClass

theorem ua_weak : Levelwise (Fibers.total uaMap.{u}) :=
  Classified.geometric Q R P j e equivClass validQ validR validP

abbrev postPaths := Vertical.paths (sum P.{u}.q Q.q)
theorem postValid : Valid postPaths.{u} :=
  Vertical.valid (sum_fib validP.endpoints validQ.endpoints)

def ua : Fibers.equivSection Q uaMap.{u} postPaths :=
  Classical.choice ((Fibers.equiv_iff uaMap validP.endpoints validQ postValid).mpr ua_weak)

theorem ua_witnesses : Triv (Fibers.proofs Q uaMap.{u} postPaths) :=
  Fibers.witnesses uaMap validP.endpoints validQ postValid ua_weak

end
end RSTT.Simplicial.UniverseExtension.VerticalUA
