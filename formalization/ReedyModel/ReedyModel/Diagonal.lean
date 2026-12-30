import Diagrams.Split.Induction
import ReedyModel.Dependent
import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps

/-! A Reedy path object and the generic lifting problem for based J. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.Split
open Transfer Double Families Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {B E X Y V : Double.{u}} {p : Hom E B}

theorem pull_triv {p : Hom E B} (a : Hom X B) (h : Triv p) :
    Triv (Sec.drop p a) := by
  unfold Triv at *
  rw [isReedyTrivialFibration_iff_rlp_monomorphisms] at *
  exact (monomorphisms _).rlp.of_isPullback (context _ _) h

structure Valid (P : Paths p) : Prop where
  endpoints : Fib P.q
  based : Triv P.source

def input {Z : BisimplicialSet.{u}} (i : obj E ⟶ Z) : Hom E (dataOf Z) :=
  raw (Functor.currying.counitIso.inv.app (diagram E) ≫ Functor.uncurry.map i)

def inputIso {Z : BisimplicialSet.{u}} (i : obj E ⟶ Z) :
    CategoryTheory.Arrow.mk (map (input i)) ≅ CategoryTheory.Arrow.mk i :=
  CategoryTheory.Arrow.isoMk (CategoryTheory.Iso.refl _) (present Z) (by ext x y z; rfl)

def outputIso {Z : BisimplicialSet.{u}} (i : Z ⟶ obj E) :
    CategoryTheory.Arrow.mk (map (extract i)) ≅ CategoryTheory.Arrow.mk i :=
  CategoryTheory.Arrow.isoMk (present Z) (CategoryTheory.Iso.refl _) (by ext x y z; rfl)

set_option maxHeartbeats 700000 in
theorem choose_paths (hp : Fib p) : ∃ P : Paths p, Valid P := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  let f := factorizationData (trivialCofibrations _) (fibrations _) (map (diagonal p))
  let P : Paths p := ⟨dataOf f.Z, extract f.p, input f.i, by
    apply Hom.ext; intro k l x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app f.fac
      (Opposite.op (SimplexCategory.mk k))) (Opposite.op (SimplexCategory.mk l))) x⟩
  have hq : Fib P.q := by
    apply (c.fib _).mp
    rw [fibration_iff]
    exact ((fibrations _).arrow_mk_iso_iff (outputIso f.p)).mpr f.hp
  have hd : Fibration (map P.source) := (c.fib _).mpr
    (isReedyFibration_comp hq (pull_fibration _ _ hp))
  have hw : WeakEquivalence (map P.r) := by
    rw [weakEquivalence_iff]
    exact ((weakEquivalences _).arrow_mk_iso_iff (inputIso f.i)).mpr f.hi.2
  have he : map P.r ≫ map P.source = 𝟙 _ := congrArg map P.src
  have := weakEquivalence_of_precomp_of_fac he
  exact ⟨P,hq,(c.triv _).mp (mem_trivialFibrations _)⟩

namespace Valid
variable {P : Paths p}

theorem lift_refl (v : Valid P) (a : Hom X E) {m : Hom Y V} (hm : Fib m) :
    Lifts (P.reflAt a) m := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have h : map (P.reflAt a) ≫ map (Sec.drop P.source a) = 𝟙 _ := rfl
  have : WeakEquivalence (map (Sec.drop P.source a)) :=
    ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr (pull_triv a v.based))).2
  have : WeakEquivalence (map (P.reflAt a)) := weakEquivalence_of_postcomp_of_fac h
  have : Cofibration (map (P.reflAt a)) := by
    rw [cofibration_iff,c.cof]
    refine (show Mono (map (P.reflAt a)) from ⟨?_⟩)
    intro Z f g e
    simpa only [Category.assoc,h,Category.comp_id] using
      congrArg (fun t => t ≫ map (Sec.drop P.source a)) e
  have : Fibration (map m) := (c.fib _).mpr hm
  exact (lifting _ _).mpr inferInstance

/-- Make one choice at the universal parameters. -/
theorem hasSolution (v : Valid P) {m : Hom Y V} (hm : Fib m) : Nonempty (P.Solution m) := by
  obtain ⟨j,b,h⟩ := v.lift_refl (P.anchor m) hm (P.datum m).map (P.motive m) (P.datum m).lies
  exact ⟨⟨⟨j,h⟩,Sec.ext b⟩⟩

def solution (v : Valid P) {m : Hom Y V} (hm : Fib m) : P.Solution m :=
  Classical.choice (v.hasSolution hm)

end Valid
end
end RSTT.Simplicial.Split
