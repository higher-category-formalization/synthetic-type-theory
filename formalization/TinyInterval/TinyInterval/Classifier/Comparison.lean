import TinyInterval.Classifier.Varying

/-! Contracting squares and comparing the two strict classifiers. -/

universe u v w t

namespace TinyInterval

open Cell

namespace Cell

/-- Simultaneously contract both directed coordinates of a square to
its initial vertex by taking the meet with a new parameter. -/
def cone (P : Cell) : Hom P.next.next.next P.next.next where
  cube x := ((x.1.1.1, x.1.1.2 && x.2), x.1.2 && x.2)
  simplex := id
  cube_mono h := by
    refine ⟨⟨h.1.1.1, ?_⟩, ?_⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true]
      exact And.imp h.1.1.2 h.2
    · rw [Bool.and_eq_true, Bool.and_eq_true]
      exact And.imp h.1.2 h.2
  simplex_mono h := h

def zero (P : Cell) := corner P false false

def erase (P : Cell) := drop P.next ≫ drop P

theorem cone_zero (P : Cell) : endpoint P.next.next false ≫ cone P = erase P ≫ zero P := by
  apply Hom.ext
  · intro x
    change ((x.1.1, x.1.2 && false), x.2 && false) = ((x.1.1, false), false)
    simp
  · intro i
    rfl

theorem cone_one (P : Cell) : endpoint P.next.next true ≫ cone P = ident P.next.next := by
  apply Hom.ext
  · intro x
    change ((x.1.1, x.1.2 && true), x.2 && true) = ((x.1.1, x.1.2), x.2)
    simp
  · intro i
    rfl

theorem cone_vertex (P : Cell) : lift (zero P) ≫ cone P = drop P ≫ zero P := rfl

end Cell

namespace Classifier

variable {X : Space.{u}} {U : Space.{v}} {E : Space.{w}}
  {p : Map E U} {A : Map X U}

theorem Covariant.square_lift (h : Covariant p A) (P : Cell) (σ : X.obj P.next.next)
    (a : E.obj P) (ha : p.app _ a = A.app _ (X.res (zero P) σ)) :
    Unique fun t => p.app _ t = A.app _ σ ∧ E.res (zero P) t = a := by
  have orig : p.app _ (E.res (erase P) a) =
      U.res (endpoint P.next.next false) (A.app _ (X.res (cone P) σ)) := by
    rw [p.natural, ha, ← A.natural, ← A.natural, X.res_comp, X.res_comp, cone_zero]
  have un := h P.next.next (X.res (cone P) σ) _ orig
  obtain ⟨l, hl, ul⟩ := un
  have endpt : p.app _ (E.res (endpoint P.next.next true) l) = A.app _ σ := by
    rw [p.natural, hl.1, ← A.natural, X.res_comp, cone_one, X.res_id]
  have start : E.res (zero P) (E.res (endpoint P.next.next true) l) = a := by
    have r := restrictLift p (zero P) hl
    rw [← A.natural, X.res_comp, cone_vertex, E.res_comp] at r
    change Lift p _ (E.res (ident P) a) _ at r
    rw [E.res_id] at r
    have e : p.app _ a = U.res (endpoint P false) (A.app _ (X.res (drop P ≫ zero P) σ)) := by
      rw [ha, ← A.natural, X.res_comp]
      rfl
    have c : Lift p (A.app _ (X.res (drop P ≫ zero P) σ)) a (E.res (drop P) a) := by
      constructor
      · rw [p.natural, ha, ← A.natural, X.res_comp]
      · exact (E.res_comp _ _ _).trans (E.res_id _)
    have k := (h P (X.res (drop P ≫ zero P) σ) a e).eq r c
    rw [E.res_comp, ← endpoint_natural, ← E.res_comp, k]
    exact (E.res_comp _ _ _).trans (E.res_id _)
  refine ⟨_, ⟨endpt, start⟩, ?_⟩
  rintro t ⟨ht, z⟩
  have e : E.res (cone P) t = l := by
    apply ul
    constructor
    · rw [p.natural, ht, A.natural]
    · rw [E.res_comp, cone_zero, ← E.res_comp, z]
  rw [← e, E.res_comp, cone_one, E.res_id]

theorem Covariant.horn (h : Covariant p A) (P : Cell) (σ : X.obj P.next.next)
    (leg : Hom P.next P.next.next) (r : Bool) (fixed : leg ≫ cut P = leg)
    (common : endpoint P false ≫ leg = endpoint P r ≫ bottom P)
    (l b : E.obj P.next)
    (pl : p.app _ l = U.res (bottom P) (A.app _ σ))
    (pb : p.app _ b = U.res leg (A.app _ σ))
    (same : E.res (endpoint P r) l = E.res (endpoint P false) b) :
    Unique (Filler p (P := P) (A.app _ σ) leg l b) := by
  have z : p.app _ (E.res (endpoint P false) l) = A.app _ (X.res (zero P) (X.res (cut P) σ)) := by
    rw [p.natural, pl, U.res_comp, X.res_comp, A.natural]
    rfl
  obtain ⟨t, ⟨ht, vt⟩, ut⟩ := h.square_lift P (X.res (cut P) σ) _ z
  have bottom_t : E.res (bottom P) t = l := by
    have orig : p.app _ (E.res (endpoint P false) l) =
        U.res (endpoint P false) (A.app _ (X.res (bottom P) σ)) := by
      rw [p.natural, pl, A.natural]
    apply (h P (X.res (bottom P) σ) _ orig).eq
    · constructor
      · rw [p.natural, ht, ← A.natural, X.res_comp, cut_bottom]
      · rw [E.res_comp]
        exact vt
    · exact ⟨pl.trans (A.natural _ _).symm, rfl⟩
  have leg_t : E.res leg t = b := by
    have orig : p.app _ (E.res (endpoint P false) b) =
        U.res (endpoint P false) (A.app _ (X.res leg σ)) := by
      rw [p.natural, pb, A.natural]
    apply (h P (X.res leg σ) _ orig).eq
    · constructor
      · rw [p.natural, ht, ← A.natural, X.res_comp, fixed]
      · rw [E.res_comp, common, ← E.res_comp, bottom_t, same]
    · exact ⟨pb.trans (A.natural _ _).symm, rfl⟩
  have fixed_t : E.res (cut P) t = t := by
    apply ut
    constructor
    · rw [p.natural, ht, ← A.natural, X.res_comp, cut_idempotent]
    · rw [E.res_comp]
      exact vt
  refine ⟨t, ⟨fixed_t, ht.trans (A.natural _ _), bottom_t, leg_t⟩, ?_⟩
  rintro k ⟨_, hk, bk, _⟩
  apply ut
  exact ⟨hk.trans (A.natural _ _).symm,
    ((E.res_comp (endpoint P false) (bottom P) k).symm).trans (congrArg _ bk)⟩

theorem Covariant.inner (h : Covariant p A) : Inner p A :=
  fun P σ l b => h.horn P σ (far P) true (cut_far P) rfl l b

theorem Covariant.universal (h : Covariant p A) (P : Cell) (x : X.obj P.next)
    (l : E.obj P.next) (pl : p.app _ l = A.app _ x) : Universal p A (P := P) x l := by
  intro Q f σ low b high same
  apply h.horn Q σ (diagonal Q) false (cut_diagonal Q) rfl
  · rw [p.natural, pl, ← A.natural, ← A.natural, low]
  · exact high.trans (A.natural _ _)
  · exact same.symm

theorem Covariant.cocartesian (h : Covariant p A) {fiber : Test U} (hf : fiber.Section A) :
    Cocartesian p fiber A := by
  refine ⟨hf, h.inner, ?_⟩
  intro P x a e
  obtain ⟨l, hl, _⟩ := h P x a e
  exact ⟨l, hl, h.universal P x l hl.1⟩

theorem Covariant.selected_local (h : Covariant p A) : Selected p (locally p) A := by
  intro P x a e
  obtain ⟨l, hl, u⟩ := h P x a e
  exact ⟨l, ⟨hl, (h.universal P x l hl.1).local_test hl.1⟩, fun k hk => u _ hk.1⟩

/-- The comparison S → Cat over U whenever every code of S satisfies
the chosen fiber criterion. This proof uses no Geometry parameter. -/
def includeS (p : Map E U) (fiber : Test U) (hf : fiber.Section (acov p).forget) :
    Map (S p) (Cat p fiber) :=
  (catTest p fiber).classify ⟨(acov p).forget, (cat_section p fiber _).mpr
    ⟨hf, (generic_S p).inner, (generic_S p).selected_local⟩⟩

theorem includeS_over (p : Map E U) (fiber : Test U) (hf : fiber.Section (acov p).forget) :
    (catTest p fiber).forget.comp (includeS p fiber hf) = (acov p).forget := rfl

end Classifier

end TinyInterval
