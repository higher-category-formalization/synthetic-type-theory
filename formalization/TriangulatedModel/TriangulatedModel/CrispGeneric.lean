import TriangulatedModel.CrispChange

/-!
# Two universal flat parameters

Every pair of names under a flat lock factors through a single
parameter space. The representing object and its counit come by
base change from the first name alone. The proof of equivalence
uses both names and strictly reindexes.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory

namespace Crisp.Generic
open Context

abbrev names := point.obj Universe.U.{u}
abbrev pairs := names.{u} ⨯ names.{u}
abbrev first : pairs.{u} ⟶ names.{u} := prod.fst
abbrev second : pairs.{u} ⟶ names.{u} := prod.snd

abbrev principal : constant.obj names.{u} ⟶ Universe.U.{u} :=
  RSTT.Triangulated.counit.app _

abbrev input : Fam names.{u} := Over.mk (pullback.fst principal.{u} Universe.generic)

theorem input_code : Universe.HasCode input.{u}.hom :=
  ⟨principal.{u}, pullback.snd principal.{u} Universe.generic, (IsPullback.of_hasPullback _ _).flip⟩

abbrev variableAt (i : pairs.{u} ⟶ names.{u}) : Fam pairs.{u} :=
  Over.mk (pullback.fst (constant.map i) input.hom)

abbrev project (i : pairs.{u} ⟶ names.{u}) : (variableAt i).left ⟶ input.left :=
  pullback.snd _ _

theorem square (i : pairs.{u} ⟶ names.{u}) :
    IsPullback (project i) (variableAt i).hom input.hom (constant.map i) :=
  (IsPullback.of_hasPullback _ _).flip

theorem code (i : pairs.{u} ⟶ names.{u}) : Universe.HasCode (variableAt i).hom :=
  input_code.pull (square i)

abbrev A := variableAt first.{u}
abbrev D := variableAt second.{u}

variable (n : ℕ)

abbrev liftR := change n (A := input.{u}) (B := A) (square first)

theorem pulled : IsPullback (liftR.{u} n) ((R n).obj A).hom ((R n).obj input).hom
    (constant.map first) :=
  change_square n (A := input) (B := A) (square first)

theorem pulled_counit :
    (Tiny.P n).map (liftR.{u} n) ≫ (ε n input).left = (ε n A).left ≫ project first :=
  ε_change n (A := input) (B := A) (square first)

variable {Γ Δ : Cubes.{u+1}} (a b : (universeType (shapeLock.obj Γ)).Value)

def parameter : shapeLock.obj Γ ⟶ constant.obj pairs.{u} :=
  constant.map (prod.lift (point.map a.val) (point.map b.val))

theorem name (a : (universeType (shapeLock.obj Γ)).Value) :
    constant.map (point.map a.val) ≫ principal = a.val := by
  have w : RSTT.Triangulated.counit.app (shapeLock.obj Γ) = 𝟙 _ := by
    ext X : 2
    exact Category.id_comp _
  have h := RSTT.Triangulated.counit.naturality a.val
  rw [w,Category.id_comp] at h
  exact h

theorem left : parameter a b ≫ constant.map first ≫ principal = a.val := by
  rw [parameter,← Category.assoc,← Functor.map_comp,first,prod.lift_fst]
  exact name a

theorem right : parameter a b ≫ constant.map second ≫ principal = b.val := by
  rw [parameter,← Category.assoc,← Functor.map_comp,second,prod.lift_snd]
  exact name b

theorem parameter_pull (f : Δ ⟶ Γ) :
    parameter (Context.change a (shapeLock.map f)) (Context.change b (shapeLock.map f)) =
      shapeLock.map f ≫ parameter a b := by
  change constant.map (prod.lift (point.map (shapeLock.map f ≫ a.val))
    (point.map (shapeLock.map f ≫ b.val))) = constant.map (point.map (shapeLock.map f)) ≫ _
  rw [parameter,← Functor.map_comp,Limits.prod.comp_lift,Functor.map_comp,Functor.map_comp]
  rfl

theorem first_variable :
    IsPullback ((project first) ≫ pullback.snd principal.{u} Universe.generic)
      A.hom Universe.generic (constant.map first ≫ principal) :=
  (square first).paste_horiz (IsPullback.of_hasPullback _ _).flip

theorem second_variable :
    IsPullback ((project second) ≫ pullback.snd principal.{u} Universe.generic)
      D.hom Universe.generic (constant.map second ≫ principal) :=
  (square second).paste_horiz (IsPullback.of_hasPullback _ _).flip

def choose (a : (universeType (shapeLock.obj Γ)).Value) :
    (universeType (shapeLock.obj Γ)).Value :=
  representation n input input_code (constant.map (point.map a.val))

theorem choose_subst (f : Δ ⟶ Γ) :
    choose n (Context.change a (shapeLock.map f)) = Context.change (choose n a) (shapeLock.map f) := by
  change representation n input input_code (constant.map (point.map (shapeLock.map f ≫ a.val))) = _
  rw [point.map_comp,constant.map_comp]
  exact representation_subst n input input_code _ f

theorem represents :
    ∃ t : ((R n).obj A.{u}).left ⟶ Universe.Total.{u}, ∃ r : constant.obj pairs.{u} ⟶ Universe.U.{u},
      IsPullback t ((R n).obj A).hom Universe.generic r ∧
        parameter a b ≫ r = (choose n a).val := by
  let Y := display _ (R_code n input.{u} input_code)
  let h := bounded _ (R_code n input.{u} input_code)
  refine ⟨liftR n ≫ Y.tag h,constant.map first ≫ Y.name h,
    (pulled n).paste_horiz (Y.names h),?_⟩
  rw [parameter,← Category.assoc,← Functor.map_comp,first,prod.lift_fst]
  rfl

abbrev proposition := witnessType n D A (code second) (code first) (parameter a b)

def proof : (proposition n a b).Value := witness n D A _ _ _

theorem proof_pull (f : Δ ⟶ Γ) :
    (proof n (Context.change a (shapeLock.map f)) (Context.change b (shapeLock.map f))).val =
      f ≫ (proof n a b).val := by
  refine Eq.trans ?_ (witness_pull n D A (code second) (code first) (parameter a b) f)
  exact congrArg (fun x => (show Δ ⟶ Fibers.isEquiv (comparison n D A (code second) (code first)) from
    (witness n D A (code second) (code first) x).val))
    (parameter_pull a b f)

theorem equivalence : trivialFibrations _ (proposition n a b).projection :=
  contractible n D A _ _ _

end Crisp.Generic
end RSTT.Triangulated
