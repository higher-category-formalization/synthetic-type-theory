import UniverseExtension.Internal
import UniverseExtension.Classifier

/-! The J-induced map from paths of codes to equivalences. -/
open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.UniverseExtension.Maps
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev universeDisplay := terminalMap U.{u}

theorem universe_fib : Fib universeDisplay.{u} :=
  (isReedyFibration_iff_isReedyFibrant_of_isTerminal terminalObj _).mpr fibrant_codes

abbrev flatten : Hom (diagonals universeDisplay.{u}) pairs.{u} :=
  pair (Sec.drop _ _) (Sec.var _ _).map

def identity : Hom U.{u} Object.{u} := pack (Sec.var family (.id _))

theorem identity_weak : Weak (total (read identity.{u})) := by
  have t : total (read identity.{u}) = .id _ :=
    congrArg total (read_pack (Sec.var family (.id _)))
  rw [t]
  obtain ⟨M,c⟩ := compatible.{u+1}
  let _ := M
  unfold Weak
  rw [← c.weak]
  exact mem_weakEquivalences (𝟙 _)

variable (Q : Paths family.{u}) (R : Paths (sum family Q.q))
abbrev equivalences := endpoints.comp (witness Q R)

theorem comp_fib {X Y Z : Double.{u}} {p : Hom X Y} {q : Hom Y Z}
    (hp : Fib p) (hq : Fib q) : Fib (q.comp p) := by
  have h := isReedyFibration_comp (f := Reedy.map p) (g := Reedy.map q) hp hq
  exact h

theorem equivalences_fib (v : Valid Q) (w : Valid R) : Fib (equivalences Q R) :=
  comp_fib (witness_fib Q R v w) endpoints_fib

theorem id_witness (v : Valid Q) (w : Valid R) : Nonempty (Sec (witness Q R) identity) := by
  obtain ⟨s⟩ := (Fibers.equiv_iff (read identity) genericReedy v w).mpr identity_weak
  exact ⟨⟨Sec.extend identity ⟨s.map,s.lies.trans (predicate_pull Q identity)⟩,rfl⟩⟩

variable (P : Paths universeDisplay.{u})
  (j : P.Solution (equivalences Q R)) (e : Sec (witness Q R) identity)

/-- Motive of based J, evaluated at the generic source code. -/
def motive : Hom (Sec.context P.source (.id _)) pairs.{u} :=
  (flatten.comp P.q).comp (Sec.var P.source (.id _)).map

def datum : Sec (equivalences Q R) ((motive P).comp (P.reflAt (.id _))) :=
  ⟨e.map,(congrArg endpoints.comp e.lies).trans (congrArg flatten.comp P.factors.symm)⟩

def allPaths : Hom P.H (Sec.context P.source (.id _)) :=
  Sec.extend P.source ⟨.id _,rfl⟩

/-- The prescribed solution of J is used at the underlying display.
The choice of the identity witness is explicit. -/
def idToEquiv := (Paths.eliminate j (datum Q R P e)).map.comp (allPaths P)

theorem idToEquiv_over :
    (equivalences Q R).comp (idToEquiv Q R P j e) = flatten.comp P.q :=
  congrArg (fun f => Hom.comp f (allPaths P)) (Paths.eliminate j (datum Q R P e)).lies

theorem idToEquiv_beta : (idToEquiv Q R P j e).comp P.r = e.map := by
  have h : (allPaths P).comp P.r = P.reflAt (.id _) :=
    Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at P.src z) rfl)
  have b := congrArg Sec.map (Paths.beta j (datum Q R P e))
  exact (congrArg (Paths.eliminate j (datum Q R P e)).map.comp h).trans b

/-- Second projection and the corresponding path endpoint are weak
equivalences, hence so is every comparison preserving endpoints. -/
theorem idToEquiv_weak (v : Valid Q) (w : Valid R) (r : Valid P) :
    Weak (idToEquiv Q R P j e) := by
  obtain ⟨M,c⟩ := compatible.{u+1}
  let _ := M
  have s : Reedy.map P.r ≫ Reedy.map P.source = 𝟙 _ := congrArg Reedy.map P.src
  have t : Reedy.map P.r ≫ Reedy.map P.target = 𝟙 _ := congrArg Reedy.map P.tgt
  have : WeakEquivalence (Reedy.map P.source) :=
    ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr r.based)).2
  have : WeakEquivalence (Reedy.map P.r) := weakEquivalence_of_postcomp_of_fac s
  have : WeakEquivalence (Reedy.map P.target) := weakEquivalence_of_precomp_of_fac t
  have : WeakEquivalence (Reedy.map (target.comp (witness Q R))) :=
    ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr (second_trivial Q R v w))).2
  have k : Reedy.map (idToEquiv Q R P j e) ≫ Reedy.map (target.comp (witness Q R)) =
      Reedy.map P.target :=
    congrArg Reedy.map (congrArg right.comp (idToEquiv_over Q R P j e))
  unfold Weak
  rw [← c.weak,← weakEquivalence_iff]
  exact weakEquivalence_of_postcomp_of_fac k


/-- Pullback along a base isomorphism, with the comparison fixed on
the original total space. -/
def rebase {X Y Z : Double.{u+1}} (p : Hom X Y) (e : Double.Equiv Z Y) :
    Double.Equiv X (Sec.context p e.hom) where
  hom := Sec.extend (e.inv.comp p) ⟨.id _,Hom.ext fun z => (e.right (p.app z)).symm⟩
  inv := (Sec.var p e.hom).map
  left _ := rfl
  right z := Subtype.ext (Prod.ext
    ((congrArg e.inv.app z.property).trans (e.left z.val.1)) rfl)

def flattenIso : Double.Equiv (diagonals universeDisplay.{u}) pairs.{u} where
  hom := flatten
  inv := Sec.extend left ⟨right,Hom.ext fun _ => rfl⟩
  left _ := rfl
  right _ := rfl

/-- The term used by the internal equivalence predicate. -/
def term :
    Sec (equivalences Q R) (flatten.comp (Sec.drop P.q (.id _))) :=
  ⟨(idToEquiv Q R P j e).comp (Sec.var P.q (.id _)).map,
    (congrArg (fun f => Hom.comp f (Sec.var P.q (.id _)).map)
      (idToEquiv_over Q R P j e)).trans
        (congrArg flatten.comp (Sec.var P.q (.id _)).lies)⟩

def termSquare : Comparison (idToEquiv Q R P j e) (Fibers.total (term Q R P j e)) where
  source := rebase _ ⟨.id _,.id _,fun _ => rfl,fun _ => rfl⟩
  target := rebase _ flattenIso
  comm z := Subtype.ext (Prod.ext
    ((congrArg flattenIso.inv.app (Hom.at (idToEquiv_over Q R P j e) z)).trans
      (flattenIso.left (P.q.app z))) rfl)

variable {T : Paths (equivalences Q R)} {S : Paths (sum P.q T.q)}

theorem term_weak (v : Valid Q) (w : Valid R) (r : Valid P) :
    Levelwise (Fibers.total (term Q R P j e)) :=
  (weak_size.{u+1,0} (termSquare Q R P j e)).mp (idToEquiv_weak Q R P j e v w r)

/-- A section of the internal isEquiv predicate on the J-induced map. -/
theorem univalence (v : Valid Q) (w : Valid R) (r : Valid P)
    (t : Valid T) (s : Valid S) :
    Nonempty (Fibers.equivSection T (term Q R P j e) S) :=
  (Fibers.equiv_iff _ r.endpoints t s).mpr (term_weak Q R P j e v w r)

/-- The space of these witnesses is itself contractible. -/
theorem univalence_witnesses (v : Valid Q) (w : Valid R) (r : Valid P)
    (t : Valid T) (s : Valid S) :
    Triv (Fibers.proofs T (term Q R P j e) S) :=
  Fibers.witnesses _ r.endpoints t s (term_weak Q R P j e v w r)

end RSTT.Simplicial.UniverseExtension.Maps
