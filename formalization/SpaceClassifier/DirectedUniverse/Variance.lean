import DirectedUniverse.Obstruction

/-!
# Variance of dependent products in the base

A(t) is the proposition supported at 1 in the horizontal interval. B is
the empty display. Both are left, but the ambient product A(t) → B has
a point at 0 which cannot be transported to 1.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Variance
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Transfer.Geometric Obstruction
set_option backward.isDefEq.respectTransparency false

abbrev A := vertex 1
abbrev B := Sec.drop A p

theorem leftA : tests.Pass A := by
  rintro (j|⟨m,n⟩)
  · exact (horns_iff A).mpr (horns_at 1) j
  · change Lifts (faceMap m n) A
    intro a b h
    refine ⟨unique _,rfl,Hom.ext ?_⟩
    intro k l z
    let t : (face m n).level 0 n := ⟨(constAt 0,.id _),.inl (fun _ => rfl)⟩
    have e : constAt (m := 0) 1 = intervalObject.pull (constAt (m := 0) 0)
        (.id _) (b.app (top m n)) :=
      (Hom.at h t).trans (b.nat (constAt (m := 0) 0) (.id n) (top m n))
    refine Eq.trans ?_ (b.nat z.1 z.2 (top m n)).symm
    apply Transfer.Arrow.ext
    intro i
    let f : Transfer.Arrow m 1 := b.app (top m n)
    have h₀ : (1 : Fin 2) = f 0 := congrArg (fun g : Transfer.Arrow 0 1 => g 0) e
    let r : Transfer.Arrow k m := z.1
    exact le_antisymm (le_trans h₀.le (f.mono (Fin.zero_le (r i)))) (Fin.le_last _)

theorem leftB : tests.Pass B := tests.pull (pullback A p) leftA

theorem impossible {m n} (z : (Sec.context A p).level m n) : False :=
  (by decide : (1 : Fin 2) ≠ 0) (congrArg (fun x : Transfer.Arrow m 1 => x 0) z.property)

abbrev body := unique (Sec.context A (.id _))
abbrev product := Sec.drop (function A B) (encode body).map

theorem fib : Fib product :=
  pull_fibration _ _ (function_fib ((test_iff A).mp leftA).1 ((test_iff B).mp leftB).1)

def y : Hom (rectangle 1 0) intervalObject := ⟨fun z => z.1, fun _ _ _ => rfl⟩

theorem at_zero : y.comp (faceMap 1 0) = p.comp (unique _) := by
  apply Hom.ext
  intro m n z
  obtain e|⟨k,e⟩ := z.property
  · exact Transfer.Arrow.ext e
  · exact False.elim (e 0 ((show ∀ a b : Fin 1, a = b by decide) _ _))

theorem empty_domain {m n} (z : (Sec.context A (y.comp (faceMap 1 0))).level m n) : False :=
  impossible (m := m) (n := n) ⟨((),()),z.property.trans (Hom.at at_zero z.val.1)⟩

theorem reindex {W : Double.{0}} (t : Hom W intervalObject) :
    (encode (unique (Sec.context A t))).map = (encode body).map.comp t :=
  name_pull body t

def start : Sec (function A B) ((encode body).map.comp (y.comp (faceMap 1 0))) :=
  let f : Sec B (unique (Sec.context A (y.comp (faceMap 1 0)))) :=
    ⟨⟨fun z => False.elim (empty_domain z),fun _ _ z => False.elim (empty_domain z)⟩,rfl⟩
  ⟨(lam f).map,(lam f).lies.trans (reindex _)⟩

theorem no_extension : ¬ Nonempty (Sec (function A B) ((encode body).map.comp y)) := by
  rintro ⟨s⟩
  let f := applyAt (q := B) (unique (Sec.context A y)) ⟨s.map,s.lies.trans (reindex y).symm⟩
  let z : (Sec.context A y).level 0 0 := ⟨((constAt 1,constAt 0),()),rfl⟩
  exact impossible (f.map.app z)

theorem fails : ¬ tests.Pass product := by
  intro h
  have l : Lifts (faceMap 1 0) product := h (.inr (1,0))
  have e := ((pullback (function A B) (encode body).map).extendsOver y _).mp
    ((lifts_iff _ _).mp l y)
  obtain ⟨f,_⟩ := e start
  exact no_extension ⟨f⟩

theorem not_closed :
    IsReedyLeftFibration (map A) ∧ IsReedyLeftFibration (map B) ∧
    Fib product ∧ ¬ IsReedyLeftFibration (map product) :=
  ⟨(test_iff A).mp leftA,(test_iff B).mp leftB,fib,fun h => fails ((test_iff _).mpr h)⟩

end RSTT.Simplicial.DirectedUniverse.Variance
