import Diagrams.Split.Cones
import ReedyModel.Diagonal
import ReedyModel.Path

/-! Internal contractibility detects acyclic Reedy fibrations over arbitrary bases. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.Split
open Transfer Double Families Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {B E X Y V : Double.{u}} {p : Hom E B}

def readMap (f : obj B ⟶ obj E) : Hom B E :=
  raw (Functor.currying.counitIso.inv.app (diagram B) ≫
    Functor.uncurry.map f ≫ Functor.currying.counitIso.hom.app (diagram E))

theorem criterion (hp : Fib p) {P : Paths p} (v : Valid P) :
    Triv p ↔ ∃ (s : Hom B E) (h : Hom E P.H), p.comp s = .id B ∧
      P.source.comp h = s.comp p ∧ P.target.comp h = .id E := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have hc (Z : BisimplicialSet.{u}) : IsCofibrant Z := by
    rw [isCofibrant_iff, cofibration_iff, c.cof]
    exact inferInstanceAs (Mono _)
  have := hc (obj B)
  have := hc (obj E)
  have := (c.fib _).mpr hp
  have := (c.fib _).mpr v.endpoints
  have e : map P.r ≫ map P.source = 𝟙 _ := congrArg map P.src
  have : WeakEquivalence (map P.source) :=
    ((mem_trivialFibrations_iff _).mp ((c.triv _).mpr v.based)).2
  have : WeakEquivalence (map P.r) := weakEquivalence_of_postcomp_of_fac e
  refine (c.triv _).symm.trans ((Reedy.contraction_iff (context p p).flip
    (map P.r) (map P.q) e (congrArg map P.tgt)).trans ?_)
  constructor
  · rintro ⟨s,h,h₀,h₁,h₂⟩
    exact ⟨readMap s, readMap h, congrArg readMap h₀, congrArg readMap h₁, congrArg readMap h₂⟩
  · rintro ⟨s,h,h₀,h₁,h₂⟩
    exact ⟨map s, map h, congrArg map h₀, congrArg map h₁, congrArg map h₂⟩

namespace Paths
variable (P : Paths p) (a : Hom X B)
def pairsOver (p : Hom E B) (a : Hom X B) :
    Hom (diagonals (Sec.drop p a)) (diagonals p) :=
  let d := Sec.drop p a
  let v := (Sec.var p a).map
  Sec.extend (v.comp (Sec.drop d d)) ⟨v.comp (Sec.var d d).map,by
    apply Hom.ext; intro k l z
    exact z.val.2.property.trans ((congrArg a.app z.property).trans z.val.1.property.symm)⟩

theorem pairs_square (p : Hom E B) (a : Hom X B) :
    IsPullback (map (pairsOver p a)) (map (Sec.drop (Sec.drop p a) (Sec.drop p a)))
      (map (Sec.drop p p)) (map (Sec.var p a).map) := by
  refine IsPullback.of_right ?_ rfl (context p p)
  rw [(context p a).w]
  exact (context _ _).paste_horiz (context p a)

def changeBase : Paths (Sec.drop p a) where
  H := Sec.context P.q (pairsOver p a)
  q := Sec.drop _ _
  r := Sec.extend (diagonal (Sec.drop p a))
    ⟨P.r.comp (Sec.var p a).map,congrArg (fun f => Hom.comp f (Sec.var p a).map) P.factors⟩
  factors := rfl

theorem changeBase_valid (v : Valid P) : Valid (P.changeBase a) := by
  refine ⟨pull_fibration _ _ v.endpoints,?_⟩
  have h := v.based
  unfold Triv at *
  rw [isReedyTrivialFibration_iff_rlp_monomorphisms] at *
  exact (monomorphisms _).rlp.of_isPullback
    ((context P.q (pairsOver p a)).paste_vert (pairs_square p a)) h

theorem contraction_iff (hp : Fib p) (v : Valid P) :
    Nonempty (P.Contr a) ↔ Triv (Sec.drop p a) := by
  let d := Sec.drop p a
  let w := (Sec.var p a).map
  let k := (Sec.var P.q (pairsOver p a)).map
  rw [criterion (pull_fibration p a hp) (P.changeBase_valid a v)]
  constructor
  · rintro ⟨z⟩
    let c := P.external z
    let h := Sec.extend ((graph c.center).comp d)
      (p := d) (⟨.id _,rfl⟩ : Sec d (d.comp ((graph c.center).comp d)))
    exact ⟨graph c.center, Sec.extend h ⟨c.path.map,c.path.lies⟩,rfl,rfl,rfl⟩
  · rintro ⟨s,h,h₀,h₁,h₂⟩
    let c : Sec p a := ⟨w.comp s,by
      apply Hom.ext; intro i j x
      exact (s.app x).property.trans (congrArg a.app (Hom.at h₀ x))⟩
    refine ⟨P.internal ⟨c,k.comp h,?_⟩⟩
    apply Hom.ext; intro i j x
    refine (h.app x).property.trans (Subtype.ext (Prod.ext ?_ ?_))
    · exact congrArg w.app (Hom.at h₁ x)
    · exact congrArg w.app (Hom.at h₂ x)

end Paths

end
end RSTT.Simplicial.Split
