import TriangulatedModel.Classifier
/-!
# Prescribing names of small families

A chosen code on a monomorphism fixes both the names of its fibers
and the tags of its elements. Replacing the presentation on the image
gives those exact names back under restriction.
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

namespace Universe.Align
attribute [local semireducible] SimplexCategory.Hom
variable {E B D A : Raw.{u+1}} {p : E ⟶ B} {d : D ⟶ A}
  {i : D ⟶ E} {j : A ⟶ B} {c : A ⟶ codes.{u}} {g : D ⟶ terms.{u}} {I J : Site}

def fiberEquiv (s : IsPullback i d p j) (x : A.obj I) : Fiber d x ≃ Fiber p (j.app I x) :=
  let f : Fiber d x → Fiber p (j.app I x) := fun y =>
    ⟨i.app I y.val, (ConcreteCategory.congr_hom (s.app I).w y.val).trans (congrArg (j.app I) y.2)⟩
  Equiv.ofBijective f (by
    constructor
    · intro y z h
      exact Subtype.ext (Types.ext_of_isPullback (s.app I) (congrArg Subtype.val h)
        (y.2.trans z.2.symm))
    · rintro ⟨e,h⟩
      obtain ⟨z,hz,kz⟩ := Types.exists_of_isPullback (s.app I) e x h
      exact ⟨⟨z,kz⟩,Subtype.ext hz⟩)

variable (s : IsPullback i d p j) (t : IsPullback g d forget c) (S : Chart p)

def given (s : IsPullback i d p j) (t : IsPullback g d forget c) (x : A.obj I) :
    Piece p (j.app I x) where
  slot := (genericChart (c.app I x)).slot
  read := (genericChart (c.app I x)).read.trans
    ((fiberEquiv t x).symm.trans (fiberEquiv s x))

def align (s : IsPullback i d p j) (t : IsPullback g d forget c) (S : Chart p) : Chart p :=
  fun {I} y => by
    classical
    exact if h : ∃ x, j.app I x = y then h.choose_spec ▸ given s t h.choose else S y

theorem align_eq [Mono j] (x : A.obj I) :
    align s t S (j.app I x) = given s t x := by
  dsimp only [align]
  split
  · rename_i h
    have hm := (NatTrans.mono_iff_mono_app j).mp inferInstance I
    have e : h.choose = x := (mono_iff_injective _).mp hm h.choose_spec
    have tr {z : A.obj I} (eq : z = x) (he : j.app I z = j.app I x) :
        he ▸ given s t z = given s t x := by cases eq; rfl
    exact tr e h.choose_spec
  · exact False.elim (by rename_i h; exact h ⟨x,rfl⟩)

variable [Mono j]

theorem slots (x : A.obj I) {y : B.obj I} {F : Code.{u} I}
    (e : j.app I x = y) (h : c.app I x = F) :
    (align s t S y).slot = F.slot (𝟙 I) := by
  cases e
  cases h
  exact congrArg Piece.slot (align_eq s t S x)

theorem values (x : A.obj I) {y : B.obj I} {F : Code.{u} I}
    (e : j.app I x = y) (h : c.app I x = F)
    (v : (align s t S y).slot) (w : F.slot (𝟙 I)) (r : HEq v w) :
    ∃ z : D.obj I, d.app I z = x ∧ i.app I z = Chart.read (align s t S) y v ∧
      g.app I z = (⟨F,w⟩ : terms.obj I) := by
  cases e
  cases h
  have agree {H H' : Piece p (j.app I x)} (he : H = H')
      (v : H.slot) (w : H'.slot) (hv : HEq v w) : H.read v = H'.read w := by
    cases he
    cases eq_of_heq hv
    rfl
  let a := (genericChart (c.app I x)).read w
  let z := (fiberEquiv t x).symm a
  refine ⟨z.val,z.property,?_,congrArg Subtype.val ((fiberEquiv t x).apply_symm_apply a)⟩
  exact congrArg Subtype.val (agree (align_eq s t S x) v w r).symm

theorem match_slot {V W : Type u} (h : V = W) (w : W) : ∃ v : V, HEq v w := by
  cases h
  exact ⟨w,HEq.rfl⟩

theorem recover (x : A.obj I) {y : B.obj I} {F : Code.{u} I}
    (e : j.app I x = y) (h : c.app I x = F)
    (v : (align s t S y).slot) (w : F.slot (𝟙 I))
    (z : D.obj I) (dz : d.app I z = x) (iz : i.app I z = Chart.read (align s t S) y v)
    (gz : g.app I z = (⟨F,w⟩ : terms.obj I)) : HEq v w := by
  obtain ⟨v',ev⟩ := match_slot (slots s t S x e h) w
  obtain ⟨z',dz',iz',gz'⟩ := values s t S x e h v' w ev
  have ez := Types.ext_of_isPullback (t.app I) (gz.trans gz'.symm) (dz.trans dz'.symm)
  have ev' := Chart.inj (align s t S) y (iz.symm.trans ((congrArg (i.app I) ez).trans iz'))
  exact ev'.symm ▸ ev

theorem code_eq {F G : Code.{u} I}
    (s : ∀ {J : Site} (z : I ⟶ J), F.slot z = G.slot z)
    (w : ∀ {J K : Site} (a : J ⟶ K) (z : I ⟶ J)
      (v : F.slot z) (w : G.slot z), HEq v w → HEq (F.res a z v) (G.res a z w)) :
    F = G := by
  have h : @F.slot = @G.slot := by funext J z; exact s z
  cases F
  cases G
  cases h
  congr 1
  funext J K a z v
  exact eq_of_heq (w a z v v HEq.rfl)

theorem names : j ≫ Chart.classify (align s t S) = c := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  apply code_eq
  · intro J z
    exact slots s t S (A.map z x) (nat j z x) (nat c z x)
  · intro J K a z v w he
    obtain ⟨b,db,ib,gb⟩ := values s t S (A.map z x) (nat j z x) (nat c z x) v w he
    refine recover s t S (A.map (z ≫ a) x) (nat j _ _) (nat c _ _) _ _ (D.map a b) ?_ ?_ ?_
    · rw [nat, db, A.map_comp]
      rfl
    · rw [nat, ib]
      exact (Chart.read_write _ _ _ _).symm
    · rw [nat, gb]
      rfl

theorem tags : i ≫ Chart.tag (align s t S) = g := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨F,w,h⟩ : ∃ (F : Code.{u} I) (w : F.slot (𝟙 I)),
      g.app I z = (⟨F,w⟩ : terms.obj I) := ⟨_,_,rfl⟩
  have hx : c.app I (d.app I z) = F :=
    (ConcreteCategory.congr_hom (t.app I).w.symm z).trans (congrArg (forget.app I) h)
  let y := p.app I (i.app I z)
  let u := (Chart.point y).app I ⟨𝟙 I⟩
  have e : y = u := (ConcreteCategory.congr_hom (B.map_id I) y).symm
  have ex : j.app I (d.app I z) = y := ConcreteCategory.congr_hom (s.app I).w.symm z
  have hc : Chart.localCode (align s t S) (Chart.point y) = F :=
    (congrArg (fun y => Chart.localCode (align s t S) (Chart.point y)) ex.symm).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (names s t S) I) (d.app I z)).trans hx)
  have ht := recover s t S (d.app I z) (ex.trans e) hx
    (Chart.write (align s t S) u (i.app I z) e) w z rfl (Chart.read_write _ _ _ e).symm h
  exact (Sigma.ext hc ht).trans h.symm

end Universe.Align
end RSTT.Triangulated
