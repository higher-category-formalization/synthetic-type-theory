import DirectedInverse.Collage
import DirectedInverse.Fill

/-!
# The weighted limit is a left fibration

In a mixed simplex the entire initial region belongs to the horizontal
boundary. Horn filling then uses only the target lift. For the initial
vertex test we first extend in the source, then use the relative lift
over the entire initial region.
-/
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Inverse
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension Families.Covariant Transfer.Geometric
universe u v w r
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000


variable {A B Γ : Double.{u}} {X Y : Double.{0}}
  {p : Hom A Γ} {q : Hom B Γ} {f : Hom A B} {m n : ℕ}

def dataAt (v : Hom Y (collage f)) (t : Hom Y intervalObject)
    (e : t = (index f).comp v) : Hom (cut t) A := by
  subst t
  exact source f v

theorem data_eq (v : Hom Y (collage f)) (t : Hom Y intervalObject)
    (e : t = (index f).comp v) :
    f.comp (dataAt v t e) = ((target f).comp v).comp (incl t) := by
  subst t
  exact source_eq f v

theorem data_app (v : Hom Y (collage f)) (t : Hom Y intervalObject)
    (e : t = (index f).comp v) (z : (cut t).level m n) h :
    (dataAt v t e).app z = (v.app z.val).atZero h := by
  subst t
  rfl

/-- A square for the total display amounts to two compatible partial sections. -/
def Extends (q : Hom B Γ) (f : Hom A B) (j : Hom Y X) : Prop :=
  ∀ (s : Hom X Γ) (t : Hom X intervalObject)
    (b : Hom Y B) (a : Hom (cut (t.comp j)) A),
    q.comp b = s.comp j → f.comp a = b.comp (incl (t.comp j)) →
    ∃ (y : Hom X B) (x : Hom (cut t) A),
      y.comp j = b ∧ x.comp (change t j) = a ∧ q.comp y = s ∧ f.comp x = y.comp (incl t)

theorem lifts_display {j : Hom Y X} (h : Extends q f j) : Lifts j (display f q) := by
  intro v g e
  let s := (fst _ _).comp g
  let t := (snd _ _).comp g
  have ht : t.comp j = (index f).comp v := congrArg (snd _ _).comp e.symm
  obtain ⟨y,x,hy,hx,ey,ex⟩ := h s t ((target f).comp v) (dataAt v _ ht)
    (congrArg (fst _ _).comp e) (data_eq v _ ht)
  refine ⟨assemble t y x ex,assemble_restrict t y x ex j v ht hy ?_,?_⟩
  · intro k l z h h'
    exact (Hom.at hx ⟨z,h⟩).trans (data_app v _ ht ⟨z,h⟩ h')
  · exact Hom.ext fun z => Prod.ext (Hom.at ey z) rfl

theorem face_extends (hp : tests.Pass p) (hq : tests.Pass q) (e : q.comp f = p)
    (m n : ℕ) : Extends q f (faceMap m n) := by
  intro s t b a hb ha
  let j := faceMap m n
  have over : p.comp a = (s.comp (incl t)).comp (change t j) := by
    rw [← e]
    exact (congrArg q.comp ha).trans (congrArg (fun d => Hom.comp d (incl (t.comp j))) hb)
  obtain ⟨x,hx,px⟩ := face_cut hp t a _ over
  obtain ⟨y,hy,py,sy⟩ := face_fill hq b (f.comp x) s hb
    (by rw [← px,← e]; rfl) (ha.symm.trans (congrArg f.comp hx.symm))
  exact ⟨y,x,hy,hx,py,sy.symm⟩

theorem horn_extends (hp : tests.Pass p) (hq : tests.Pass q) (e : q.comp f = p)
    (m n : ℕ) (r : Fin (n+2)) : Extends q f (hornMap m n r) := by
  intro s t b a hb ha
  let j := hornMap m n r
  by_cases h : t = zero _
  · have over : p.comp a = (s.comp (incl t)).comp (change t j) := by
      rw [← e]
      exact (congrArg q.comp ha).trans (congrArg (fun d => Hom.comp d (incl (t.comp j))) hb)
    obtain ⟨x,hx,px⟩ := compare_cut t j h ((horns_iff p).mp (fun i => hp (.inl i)) m n r)
      a _ over
    let w := sectionAt _ (show t.comp j = zero _ by rw [h]; rfl)
    refine ⟨f.comp (x.comp (sectionAt t h)),x,?_,hx,?_,rfl⟩
    · exact congrArg (fun d => Hom.comp d w) ((congrArg f.comp hx).trans ha)
    · exact (congrArg (fun d => Hom.comp d (x.comp (sectionAt t h))) e).trans
        (congrArg (fun d => Hom.comp d (sectionAt t h)) px)
  · have misses_zero : ∀ {k l} (z : (cut t).level k l), misses z.val.1 := by
      intro k l z
      by_contra hn
      apply h
      apply Hom.ext
      intro i j u
      refine (time_at t u.1 u.2).trans (Arrow.ext ?_)
      intro a
      have w : ∃ d, (show Arrow k m from z.val.1) d = (show Arrow i m from u.1) a := by
        by_contra! he
        exact hn ⟨_,he⟩
      obtain ⟨d,hd⟩ := w
      exact (congrArg (time t).fn hd.symm).trans (congrArg (fun y : Arrow k 1 => y d)
        ((time_at t z.val.1 z.val.2).symm.trans z.property))
    let w : Hom (cut t) (cut (t.comp j)) :=
      ⟨fun z => ⟨⟨z.val,.inl (misses_zero z)⟩,z.property⟩,fun _ _ _ => rfl⟩
    obtain ⟨y,hy,py⟩ := (horns_iff q).mp (fun i => hq (.inl i)) m n r b s hb
    refine ⟨y,a.comp w,hy,rfl,py,?_⟩
    exact (congrArg (fun d => Hom.comp d w) ha).trans
      (congrArg (fun d => Hom.comp d ((incl (t.comp j)).comp w)) hy.symm)

theorem closed (hp : tests.Pass p) (hq : tests.Pass q) (e : q.comp f = p) :
    tests.Pass (display f q) := by
  rintro (⟨m,n,j⟩|⟨m,n⟩)
  · exact lifts_display (horn_extends hp hq e m n j)
  · exact lifts_display (face_extends hp hq e m n)

theorem left (hp : IsReedyLeftFibration (map p)) (hq : IsReedyLeftFibration (map q))
    (e : q.comp f = p) : IsReedyLeftFibration (map (display f q)) :=
  (test_iff _).mp (closed ((test_iff _).mpr hp) ((test_iff _).mpr hq) e)

end
end RSTT.Simplicial.DirectedUniverse.Inverse
