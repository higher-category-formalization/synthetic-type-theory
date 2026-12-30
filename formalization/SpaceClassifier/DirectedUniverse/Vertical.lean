import UniverseExtension.Vertical

/-!
# Moving a relative lifting problem along a vertical path

For a Reedy fibration, whether a partial section extends over a fixed
monomorphism of small shapes only depends on the vertical path component
of the parameter. The partial section itself has to move too.
-/

open CategoryTheory HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension
universe u
set_option backward.isDefEq.respectTransparency false

namespace V
open UniverseExtension.Vertical
def point (t : Fin 2) : Hom Families.one Vertical.interval :=
  ⟨fun _ => vertex t,fun _ _ _ => rfl⟩

def endpoint (X : Double) (t : Fin 2) : Hom X (prod X Vertical.interval) :=
  ⟨fun z => (z,vertex t),fun _ _ _ => rfl⟩

theorem constant {m n t} (x : (hornWall 0 0 t).level m n) :
    x.val.2 = vertex t := by
  apply Transfer.Arrow.ext
  intro i
  obtain h|⟨k,h,miss⟩ := x.property
  · obtain ⟨j,h⟩ := h
    exact False.elim (h 0 ((show ∀ i j : Fin 1, i = j by decide) _ _))
  · exact (show ∀ a b t : Fin 2, b ≠ t → a ≠ b → a = t by decide) _ k t h (miss i)

def compare (t : Fin 2) : Comparison (hornMap 0 0 t) (point t) where
  source := {
    hom := unique _
    inv := ⟨fun _ => ⟨(⟨fun _ => 0,fun _ => Fin.le_refl _⟩,vertex t),
      .inr (by
        obtain ⟨k,h⟩ := (show ∀ i : Fin 2, ∃ j, j ≠ i by decide) t
        exact ⟨k,h,fun _ => h.symm⟩)⟩,fun _ _ _ => rfl⟩
    left := fun z => Subtype.ext (Prod.ext
      (Transfer.Arrow.ext fun _ => (show ∀ i j : Fin 1, i = j by decide) _ _)
      (constant z).symm)
    right := fun _ => rfl }
  target := Vertical.forget
  comm := constant

variable {E B : Double.{u}} {p : Hom E B}

set_option maxHeartbeats 700000 in
theorem trivial (t : Fin 2) (hp : Fib p) : Triv (Extension.display (point t) p) := by
  obtain ⟨M,c⟩ := compatible.{u}
  let _ := M
  have h := acyclic_horn c ((compare t).trans (growComparison (point t)))
  have hm := h.1
  rw [c.cof] at hm
  have : Mono (map (grow.{u} (point t))) := hm
  refine Weights.triv (point t) ?_ hp
  have hw := h.2
  rw [c.weak] at hw
  exact (HigherToposTheory.BisimplicialReedy.diagramWeakEquivalences_iff_geometric _).mp hw

variable {X Y : Double.{0}}

def Inj (i : Hom X Y) : Prop :=
  ∀ ⦃m n⦄ (x y : X.level m n), i.app x = i.app y → x = y

theorem lifts_small (hp : Triv p) {i : Hom X Y} (hi : Inj i) : Lifts i p := by
  have hm : Mono (map (grow.{u} i)) := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro m
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro n
    apply (mono_iff_injective _).mpr
    intro x y h
    exact ULift.ext (hi x.down y.down (ULift.ext_iff.mp h))
  rw [Triv,isReedyTrivialFibration_iff_rlp_monomorphisms] at hp
  exact changeSource (growComparison i).symm p ((lifting _ _).mpr (hp _ hm))

def empty : Double where
  level _ _ := Empty
  pull _ _ := id
  id _ := rfl
  comp _ _ _ _ _ := rfl

def skip (X : Double) : Hom empty X :=
  ⟨fun t => Empty.elim t,fun _ _ t => Empty.elim t⟩

theorem obtain_section (hp : Triv p) (a : Hom X B) : Nonempty (Sec p a) := by
  obtain ⟨x,_,h⟩ := lifts_small hp (i := skip X) (fun _ _ z => nomatch z)
    (skip E) a (Hom.ext fun z => nomatch z)
  exact ⟨x,h⟩

variable (t : Fin 2) {f : Hom (prod Y Vertical.interval) B}

def endSection (s : Sec p (f.comp (endpoint Y t))) :
    Sec p (f.comp (base Y (point t))) := s.pull (fst _ _)

/-- The given boundary at t and its extension along X × I fit together. -/
theorem relative (hp : Fib p) {i : Hom X Y} (hi : Inj i)
    (s : Sec p (f.comp (endpoint Y t)))
    (a : Sec p (f.comp (over i Vertical.interval))) (e : a.pull (endpoint X t) = s.pull i) :
    ∃ b : Sec p f, b.pull (over i Vertical.interval) = a := by
  let r := endSection t s
  have k : (Extension.display (point t) p).comp (curry a.map) =
      (Extension.name (i := point t) (a := f) r).comp i := by
    rw [← Extension.name_pull]
    apply (Extension.classify _).mpr
    rw [uncurry_curry]
    exact ⟨a.lies,congrArg (fun x => (Sec.map x).comp (fst X Families.one)) e⟩
  obtain ⟨b,eb,hb⟩ := lifts_small (trivial t hp) hi _ _ k
  refine ⟨⟨uncurry b, ((Extension.classify _).mp hb).1⟩,Sec.ext ?_⟩
  exact (congrArg uncurry eb).trans (uncurry_curry a.map)

/-- First lift the path on X from t. Solve the problem on Y at s.
Then lift back while preserving the path already chosen on X. -/
theorem slide (hp : Fib p) {i : Hom X Y} (hi : Inj i)
    (s : Fin 2) (h : ExtendsOver p (f.comp (endpoint Y s)) i) :
    ExtendsOver p (f.comp (endpoint Y t)) i := by
  intro a
  obtain ⟨term⟩ := obtain_section (trivial t hp) (Extension.name
    (i := point t) (a := f.comp (over i Vertical.interval)) (endSection t a))
  let path := Extension.openBody (i := point t) (a := f.comp (over i Vertical.interval))
    (b := endSection t a) term
  obtain ⟨z,hz⟩ := h (path.sectionOn.pull (endpoint X s))
  obtain ⟨b,hb⟩ := relative s hp hi z path.sectionOn hz.symm
  refine ⟨b.pull (endpoint Y t),Sec.ext ?_⟩
  exact (congrArg (fun x => (Sec.map x).comp (endpoint X t)) hb).trans
    (congrArg (fun x => (Sec.map x).comp (pair (Hom.id X) (unique X))) path.boundary)

end V
end RSTT.Simplicial.DirectedUniverse
