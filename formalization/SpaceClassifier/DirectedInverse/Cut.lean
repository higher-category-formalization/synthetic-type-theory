import DirectedUniverse.Left
import DirectedUniverse.Vertical

/-!
# Restriction to the initial endpoint

The locus on which an interval coordinate is zero is a subobject.
A cylinder that deforms the identity to a map into this locus gives
the extension needed for the target of a function.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Inverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Families.Covariant Transfer.Geometric
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000


variable {X : Double.{v}} {Y : Double.{w}} {Z : Double.{r}}
    {m n k l : ℕ}

def cut (t : Hom X intervalObject) : Double where
  level m n := {x : X.level m n // t.app x = constAt 0}
  pull a b z := ⟨X.pull a b z.val, by rw [t.nat, z.property]; rfl⟩
  id z := Subtype.ext (X.id z.val)
  comp a b c d z := Subtype.ext (X.comp a b c d z.val)

def incl (t : Hom X intervalObject) : Hom (cut t) X :=
  ⟨fun z => z.val,fun _ _ _ => rfl⟩

def change (t : Hom X intervalObject) (i : Hom Y X) :
    Hom (cut (t.comp i)) (cut t) :=
  ⟨fun z => ⟨i.app z.val,z.property⟩,fun a b z => Subtype.ext (i.nat a b z.val)⟩

def zero (X : Double.{v}) : Hom X intervalObject :=
  ⟨fun _ => constAt 0,fun _ _ _ => rfl⟩

def sectionAt (t : Hom X intervalObject) (h : t = zero X) : Hom X (cut t) :=
  ⟨fun z => ⟨z,Hom.at h z⟩,fun _ _ _ => rfl⟩

theorem compare_cut {E B : Double.{u}} {p : Hom E B}
    (t : Hom X intervalObject) (j : Hom Y X) (h : t = zero X)
    (l : Lifts j p) : Lifts (change t j) p := by
  intro a b e
  obtain ⟨z,s,r⟩ := l (a.comp (sectionAt _ (congrArg (fun g => Hom.comp g j) h)))
    (b.comp (sectionAt _ h))
    (congrArg (fun g => Hom.comp g (sectionAt _ (congrArg (fun g => Hom.comp g j) h))) e)
  exact ⟨z.comp (incl t),congrArg (fun g => Hom.comp g (incl (t.comp j))) s,
    congrArg (fun g => Hom.comp g (incl t)) r⟩

section Cylinder

variable {E B : Double.{u}} {p : Hom E B} {W T : Double.{0}}

theorem forward {i : Hom T W} (hi : V.Inj i)
    (hp : tests.Pass p) (f : Hom (prod W intervalObject) B)
    (s : Hom W E) (hs : p.comp s = f.comp (pinAt W 0))
    (g : Hom (prod T intervalObject) E)
    (hg : p.comp g = f.comp (over i intervalObject))
    (e : g.comp (pinAt T 0) = s.comp i) :
    ∃ z : Hom W E, p.comp z = f.comp (pinAt W 1) ∧ z.comp i = g.comp (pinAt T 1) := by
  have h := (test_iff p).mp hp
  have l : Triv (a29 p) := (a29_test _ h.1).mpr h
  let b : Hom W (Inputs p) :=
    Sec.extend (curry f) ⟨s,hs.trans (at_curry f 0).symm⟩
  have k : (a29 p).comp (curry g) = b.comp i := by
    have d : (postAt intervalObject p).comp (curry g) = (curry f).comp i :=
      (congrArg curry hg).trans (curry_pre _ _)
    exact Hom.ext fun z => Subtype.ext
      (Prod.ext (Hom.at d z) (Hom.at ((at_curry g 0).trans e) z))
  obtain ⟨a,aa,ab⟩ := V.lifts_small l hi _ _ k
  refine ⟨(atEnd E 1).comp a,?_,
    (congrArg (atEnd E 1).comp aa).trans (at_curry g 1)⟩
  exact (congrArg (fun d => (atEnd B 1).comp ((Sec.drop _ _).comp d)) ab).trans
    (at_curry f 1)

end Cylinder

/-- Every interval-valued map on a rectangle is determined by its horizontal index. -/
def time (t : Hom (rectangle m n) intervalObject) : Arrow m 1 :=
  t.app (top m n)

theorem time_at (t : Hom (rectangle m n) intervalObject) (a : Arrow k m) (b : Arrow l n) :
    t.app (a,b) = (time t).comp a :=
  t.nat a b (top m n)

def clip (r : Fin (m+1)) : Arrow m m :=
  ⟨fun i => min i r, fun h => min_le_min_right r h⟩

theorem limit (a : Arrow m 1) (h : a 0 = 0) :
    ∃ r : Fin (m+1), ∀ i, a i = 0 ↔ i ≤ r := by
  let S := Finset.univ.filter fun i => a i = 0
  have ne : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  refine ⟨S.max' ne, fun i => ⟨fun k =>
    Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩),fun k => ?_⟩⟩
  have r : a (S.max' ne) = 0 := (Finset.mem_filter.mp (S.max'_mem ne)).2
  exact le_antisymm ((a.mono k).trans r.le) (Fin.zero_le _)

variable {t : Hom (rectangle m n) intervalObject} {r : Fin (m+1)}

def move (r : Fin (m+1)) (a : Arrow k m) (s : Arrow k 1) : Arrow k m where
  fn i := if s i = 0 then min (a i) r else a i
  mono := by
    intro i j h
    by_cases e : s j = 0
    · have d := le_antisymm ((s.mono h).trans e.le) (Fin.zero_le _)
      simp only [d,e,ite_true]
      exact min_le_min_right r (a.mono h)
    simp only [e,ite_false]
    split
    · exact (min_le_left _ _).trans (a.mono h)
    · exact a.mono h

def motion (r : Fin (m+1)) (n : ℕ) :
    Hom (prod (rectangle m n) intervalObject) (rectangle m n) where
  app z := (move r z.1.1 z.2, z.1.2)
  nat _ _ _ := rfl

theorem early (h : ∀ i, time t i = 0 ↔ i ≤ r) (a : Arrow k m) (b : Arrow l n) :
    t.app ((clip r).comp a,b) = constAt 0 := by
  rw [time_at]
  exact Arrow.ext fun i => (h _).mpr (min_le_right (a i) r)

theorem fixed (h : ∀ i, time t i = 0 ↔ i ≤ r) (a : Arrow k m) (b : Arrow l n)
    (e : t.app (a,b) = constAt 0) (s : Arrow k 1) : move r a s = a := by
  rw [time_at] at e
  apply Arrow.ext
  intro i
  have d : time t (a i) = 0 := congrArg (fun y : Arrow k 1 => y i) e
  simp [move,min_eq_left ((h _).mp d)]

def retract (h : ∀ i, time t i = 0 ↔ i ≤ r) : Hom (rectangle m n) (cut t) :=
  ⟨fun z => ⟨((clip r).comp z.1,z.2),early h z.1 z.2⟩,fun _ _ _ => rfl⟩

theorem retract_incl (h : ∀ i, time t i = 0 ↔ i ≤ r) :
    (retract h).comp (incl t) = .id _ :=
  Hom.ext fun z => Subtype.ext (Prod.ext (fixed h _ _ z.property (constAt 0)) rfl)

theorem face_cut {E B : Double.{u}} {p : Hom E B} (hp : tests.Pass p)
    (t : Hom (rectangle m n) intervalObject) : Lifts (change t (faceMap m n)) p := by
  intro a b e
  by_cases h : time t 0 = 0
  · obtain ⟨r,hr⟩ := limit _ h
    let j := faceMap m n
    let d : Hom (face m n) (cut (t.comp j)) := {
      app := fun z => ⟨⟨((clip r).comp z.val.1,z.val.2),z.property.imp_left
        (fun u i => by change min (z.val.1 i) r = 0; rw [u i]; simp)⟩,
        early hr z.val.1 z.val.2⟩
      nat := fun _ _ _ => rfl }
    have hd : d.comp (incl (t.comp j)) = .id _ := by
      apply Hom.ext
      intro k l z
      exact Subtype.ext (Subtype.ext (Prod.ext
        (fixed hr _ _ z.property (constAt 0)) rfl))
    obtain ⟨x,hx,px⟩ := hp (Sum.inr (m,n)) (a.comp d) (b.comp (retract hr))
      (congrArg (fun g => Hom.comp g d) e)
    exact ⟨x.comp (incl t),
      (congrArg (fun g => Hom.comp g (incl (t.comp j))) hx).trans (congrArg a.comp hd),
      (congrArg (fun g => Hom.comp g (incl t)) px).trans (congrArg b.comp (retract_incl hr))⟩
  · have no : ∀ {k l} (z : (cut t).level k l), False := by
      intro k l z
      have g : t.app (z.val.1,z.val.2) = constAt 0 := z.property
      rw [time_at] at g
      exact h (le_antisymm ((time t).mono (Fin.zero_le ((show Arrow k m from z.val.1) 0)) |>.trans
        (congrArg (fun y : Arrow k 1 => y 0) g).le) (Fin.zero_le _))
    exact ⟨⟨fun z => (no z).elim,fun _ _ z => (no z).elim⟩,
      Hom.ext fun z => (no ((change t (faceMap m n)).app z)).elim,
      Hom.ext fun z => (no z).elim⟩

end
end RSTT.Simplicial.DirectedUniverse.Inverse
