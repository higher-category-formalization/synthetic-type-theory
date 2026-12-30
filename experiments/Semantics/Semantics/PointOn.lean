import Semantics.Sets
import Semantics.Relative

/-!
# Point comparison on a face

Separate cancellation through a shape, reindexing an ordinary telescope,
and compatibility with syntactic substitution. We can check the last step
in the tree interpretation, and the second in an arbitrary split CwF.
-/

namespace RSTT.Semantics
namespace CwF

universe o h t s
variable {N : CwF.{o,h,t,s}} {B P X : N.Con}

/-- Record the chosen telescope, its code and a typed term over it.
A single equality then compares values even if the total spaces are
only propositionally equal. -/
structure Specialization (N : CwF.{o,h,t,s}) (B X : N.Con) where
  change : N.Change B X
  family : N.Ty change.total
  term : N.Tm change.total
  typed : N.tp term = family

def Tel.specialize (Δ : N.Tel P X) {A : N.Ty X} (a : N.At A) (f : N.Hom B P) :
    N.Specialization B X :=
  let r := Δ.rebase f
  ⟨r, N.subTy A r.map, N.subTm a.val r.map, by rw [N.tp_subTm, a.property]⟩

theorem Tel.specialize_eq (Δ : N.Tel P X) {A : N.Ty X} (a : N.At A)
    {f g : N.Hom B P} (e : f = g) : Δ.specialize a f = Δ.specialize a g :=
  congrArg (Δ.specialize a) e

end CwF

namespace Restricted

universe u v
open Ordinary Interpretation Valuations Relative

variable {S : Signature} {T : Theory S} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m : Nat} {B : Base T n} {I : Cube S} {ψ : Shape I} {s t : Point S n}

abbrev Domain (M : Interpretation S) (ψ : Shape I) := {x // M.Contains ψ x}

def inclusion (x : Domain M ψ) : {x // M.Sorted I x} := ⟨x.1, x.2.1⟩

theorem mono {Y : Type v} {f g : Y → Domain M ψ}
    (e : inclusion ∘ f = inclusion ∘ g) : f = g :=
  funext fun y => Subtype.ext (congrArg (fun x : {x // M.Sorted I x} => x.val) (congrFun e y))

variable (ok : M.Models T) (hs : Typed B.cube s I) (ht : Typed B.cube t I)
  (p : Holds B (ψ.atPoint s)) (q : Holds B (ψ.atPoint t)) (e : Holds B (.eq s t))

def factor (ρ : Space M B) : Domain M ψ :=
  ⟨M.eval ρ.val s, (ρ.property.1.atPoint hs ψ).mp (ok.sound p.proof ρ.property.1 ρ.property.2)⟩

/-- The shape-relative ordinary layer is indexed by valuations satisfying
all assumptions, including the fresh point's membership in ψ. -/
def graph (pair : Space M B × Domain M ψ) : Space M (B.over ψ) := by
  obtain ⟨⟨ρ,w,h⟩, x, hx⟩ := pair
  refine ⟨push ρ x, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hx.1
    | succ i => exact w i
  · apply Interpretation.Satisfies.cons
    · intro p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      exact (M.test_subst _ _ _).mpr (h r hr)
    · exact (M.test_subst _ _ _).mpr hx.2

theorem pull_member :
    Valuations.pull ok (BaseMap.member hs p) =
      graph ∘ (fun ρ => (ρ, factor ok hs p ρ)) := by
  funext ρ
  exact Subtype.ext (pull_single ρ.val s)

include e

theorem factor_eq : factor ok hs p = factor ok ht q := by
  apply mono
  funext ρ
  exact Subtype.ext (ok.sound e.proof ρ.property.1 ρ.property.2)

theorem pair_eq :
    (fun ρ => (ρ, factor ok hs p ρ)) = (fun ρ => (ρ, factor ok ht q ρ)) := by
  rw [factor_eq ok hs ht p q e]

theorem pull_eq :
    Valuations.pull ok (BaseMap.member hs p) = Valuations.pull ok (BaseMap.member ht q) := by
  rw [pull_member, pull_member, pair_eq ok hs ht p q e]

/-- This holds for any dependent telescope already given in sets.
The proof only uses the CwF operation on the restricted arrow. -/
theorem telescope_eq {X : Type u} (Δ : sets.Tel (Space M (B.over ψ)) X)
    {A : sets.Ty X} (a : sets.At A) :
    Δ.specialize a (Valuations.pull ok (BaseMap.member hs p)) =
      Δ.specialize a (Valuations.pull ok (BaseMap.member ht q)) :=
  Δ.specialize_eq a (pull_eq ok hs ht p q e)

omit e

/-- The tree interpretation already interprets raw syntax on *all*
assignments. Package its telescope predicate, type predicate and value
before restricting to valid assignments. -/
structure Observation (M : Interpretation S) (G : Ground) where
  context : Prop
  family : Value M G → Prop
  termVal : Value M G

noncomputable def observe (M : Interpretation S) (G : Ground) (B : Base T n) (Δ : Ctx S n m) (A : Ty S n m)
    (a : Tm S n m) (ρ : Space M B) (γ : Store M G m) : Observation M G :=
  ⟨fits ρ.val γ Δ, member ρ.val γ A, term ρ.val γ a⟩

/-- Here the direction of substitution is checked on actual RSTT syntax. -/
theorem observe_ps {k : Nat} {D : Base T k} {σ : PSub S k n} (f : BaseMap D B σ)
    (G : Ground) (Δ : Ctx S k m) (A : Ty S k m) (a : Tm S k m) :
    observe M G B (Δ.ps σ) (A.ps σ) (a.ps σ) = observe M G D Δ A a ∘ Valuations.pull ok f := by
  funext ρ γ
  simp only [observe, Function.comp_apply, Valuations.pull, fits_ps, term_ps]
  exact congrArg (fun F => Observation.mk (fits (M.pull ρ.val σ) γ Δ) F
    (term (M.pull ρ.val σ) γ a)) (funext (member_ps ρ.val σ γ A))

include hs ht p q e ok in
theorem comparison (G : Ground) (Δ : Ctx S (n+1) m) (A : Ty S (n+1) m) (a : Tm S (n+1) m) :
    observe M G B (Δ.ps (.single s)) (A.ps (.single s)) (a.ps (.single s)) =
      observe M G B (Δ.ps (.single t)) (A.ps (.single t)) (a.ps (.single t)) := by
  rw [observe_ps ok (BaseMap.member hs p), observe_ps ok (BaseMap.member ht q),
    pull_eq ok hs ht p q e]

end Restricted
end RSTT.Semantics
