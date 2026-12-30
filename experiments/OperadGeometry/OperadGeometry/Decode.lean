import OperadGeometry.Basic

/-!
# Reconstructing the total string

Decode an edge by reading the map to the last vertex in its target prefix.
The compatibility equation supplies exactly the change of its source.
-/

namespace RSTT.OperadGeometry

open CategoryTheory Opposite HigherToposTheory HigherToposTheory.RelativeNerve
open scoped _root_.Simplicial
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

universe u
variable {C : Type u} [SmallCategory C] {F : C ⥤ Cat.{u,u}}

variable {n : ℕ} (s : RelativeNerve.Simplex (F ⋙ nerveFunctor) n)

namespace Read

def chain (j : Fin (n + 1)) : ComposableArrows (F.obj (s.base.obj j)) j.val :=
  SSet.yonedaEquiv (s.value j)

theorem compatible {i j : Fin (n + 1)} (h : i ≤ j) :
    (SimplexCategory.toCat.map (prefixInclusion (show i.val ≤ j.val from h))).toFunctor ⋙
      chain s j = chain s i ⋙ (F.map (s.base.map (homOfLE h))).toFunctor := by
  have e := congrArg SSet.yonedaEquiv (s.compatible h)
  rw [← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp] at e
  exact e

def last (i : Fin (n + 1)) : F.obj (s.base.obj i) :=
  (chain s i).obj (Fin.last i.val)

def pos {i j : Fin (n + 1)} (h : i ≤ j) : Fin (j.val + 1) :=
  ⟨i.val, Nat.lt_succ_of_le h⟩

def leg {i j : Fin (n + 1)} (h : i ≤ j) : pos h ⟶ Fin.last j.val :=
  homOfLE (Fin.le_last _)

theorem source {i j : Fin (n + 1)} (h : i ≤ j) :
    (F.map (s.base.map (homOfLE h))).toFunctor.obj (last s i) =
      (chain s j).obj (pos h) :=
  (CategoryTheory.Functor.congr_obj (compatible s h) (Fin.last i.val)).symm

def arrow {i j : Fin (n + 1)} (h : i ≤ j) :
    (F.map (s.base.map (homOfLE h))).toFunctor.obj (last s i) ⟶ last s j :=
  eqToHom (source s h) ≫ (chain s j).map (leg h)

theorem arrow_id (i : Fin (n + 1)) :
    arrow s (le_refl i) = eqToHom (source s (le_refl i)) := by
  change eqToHom _ ≫ (chain s i).map (𝟙 (Fin.last i.val)) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- The interior arrows of a prefix are determined by the terminating arrows
in the shorter prefixes. -/
theorem middle {i k j : Fin (n + 1)} (u : i ≤ k) (v : k ≤ j) :
    (F.map (s.base.map (homOfLE v))).toFunctor.map (arrow s u) =
      eqToHom (by
        rw [← source s (u.trans v)]
        rw [← Cat.Hom.comp_obj, ← F.map_comp, ← s.base.map_comp]
        rfl) ≫
      (chain s j).map (homOfLE (show pos (u.trans v) ≤ pos v from u)) ≫
        eqToHom (source s v).symm := by
  have e := CategoryTheory.Functor.congr_hom (compatible s v).symm (leg u)
  dsimp only [CategoryTheory.Functor.comp_map] at e
  simp only [arrow, CategoryTheory.Functor.map_comp, eqToHom_map, e, eqToHom_trans_assoc]
  rfl

def obj (i : Fin (n + 1)) : Grothendieck F := ⟨s.base.obj i, last s i⟩

def step {i j : Fin (n + 1)} (h : i ≤ j) : obj s i ⟶ obj s j :=
  ⟨s.base.map (homOfLE h), arrow s h⟩

theorem step_id (i : Fin (n + 1)) : step s (le_refl i) = 𝟙 _ := by
  refine Grothendieck.ext _ _ (s.base.map_id i) ?_
  change eqToHom _ ≫ arrow s (le_refl i) = _
  rw [arrow_id, eqToHom_trans]
  rfl

theorem step_comp {i k j : Fin (n + 1)} (u : i ≤ k) (v : k ≤ j) :
    step s (u.trans v) = step s u ≫ step s v := by
  refine Grothendieck.ext _ _ (s.base.map_comp (homOfLE u) (homOfLE v)) ?_
  dsimp only [step, Grothendieck.comp_fiber]
  rw [middle s u v]
  simp only [arrow, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← CategoryTheory.Functor.map_comp]
  rfl

end Read

def decode : ComposableArrows (Grothendieck F) n where
  obj i := Read.obj s i
  map f := Read.step s (leOfHom f)
  map_id := Read.step_id s
  map_comp f g := Read.step_comp s (leOfHom f) (leOfHom g)
/-- Recover each initial segment, including all its interior arrows. -/
theorem encode_decode : encode (decode s) = s := by
  refine RelativeNerve.Simplex.ext_value rfl fun j => heq_of_eq ?_
  suffices Prefix.chain (decode s) j = Read.chain s j by
    exact (SSet.yonedaEquiv.symm_apply_eq).mpr this
  refine CategoryTheory.Functor.ext (fun k => Read.source s
    (show Prefix.inc j k ≤ j from Nat.le_of_lt_succ k.isLt)) ?_
  intro k l f
  let u : Prefix.inc j k ≤ Prefix.inc j l := leOfHom f
  let v : Prefix.inc j l ≤ j := Nat.le_of_lt_succ l.isLt
  change eqToHom _ ≫ (F.map (s.base.map (homOfLE v))).toFunctor.map (Read.arrow s u) = _
  rw [Read.middle s u v, eqToHom_trans_assoc]
  rfl

namespace Prefix

variable (X : ComposableArrows (Grothendieck F) n)

theorem endpoint (i : Fin (n + 1)) :
    (chain X i).obj (Fin.last i.val) = (X.obj i).fiber := by
  change (F.map (X.map (𝟙 i)).base).toFunctor.obj (X.obj i).fiber = _
  rw [X.map_id, Grothendieck.id_base, F.map_id]
  rfl

theorem terminal_map {i j : Fin (n + 1)} (h : i ≤ j) :
    (chain X j).map (Read.leg h) =
      (X.map (homOfLE h)).fiber ≫ eqToHom (endpoint X j).symm := by
  let f := X.map (homOfLE h)
  have e := CategoryTheory.Functor.congr_hom
    (show (F.map (X.map (𝟙 j)).base).toFunctor = 𝟭 _ by
      rw [X.map_id, Grothendieck.id_base, F.map_id]; rfl) f.fiber
  change eqToHom _ ≫ (F.map (X.map (𝟙 j)).base).toFunctor.map f.fiber = _
  rw [e, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

theorem lift_eq {x y : Grothendieck F} (f : x ⟶ y)
    {a : F.obj x.base} {b : F.obj y.base} (ha : a = x.fiber) (hb : b = y.fiber)
    (g : (F.map f.base).toFunctor.obj a ⟶ b)
    (hg : g = eqToHom (by rw [ha]) ≫ f.fiber ≫ eqToHom hb.symm) :
    (show (⟨x.base, a⟩ : Grothendieck F) ⟶ (⟨y.base, b⟩ : Grothendieck F) from ⟨f.base, g⟩) =
      eqToHom (by rw [ha]) ≫ f ≫ eqToHom (by rw [hb]) := by
  subst a b g
  simp
  rfl

theorem read_last (i : Fin (n + 1)) : Read.last (encode X) i = (X.obj i).fiber := by
  unfold Read.last Read.chain
  simp only [encode, Equiv.apply_symm_apply]
  exact endpoint X i

theorem read_arrow {i j : Fin (n + 1)} (h : i ≤ j) :
    Read.arrow (encode X) h =
      eqToHom (congrArg (F.map (X.map (homOfLE h)).base).toFunctor.obj (read_last X i)) ≫
        (X.map (homOfLE h)).fiber ≫ eqToHom (read_last X j).symm := by
  unfold Read.arrow
  have e : Read.chain (encode X) j = chain X j := SSet.yonedaEquiv.apply_symm_apply _
  erw [CategoryTheory.Functor.congr_hom e (Read.leg h), terminal_map X h]
  simp only [eqToHom_trans_assoc, Category.assoc, eqToHom_trans]

end Prefix

theorem decode_encode (X : ComposableArrows (Grothendieck F) n) : decode (encode X) = X := by
  refine CategoryTheory.Functor.ext (fun i =>
    congrArg (fun a => (⟨(X.obj i).base, a⟩ : Grothendieck F)) (Prefix.read_last X i)) ?_
  intro i j f
  exact Prefix.lift_eq (X.map f) (Prefix.read_last X i) (Prefix.read_last X j)
    (Read.arrow (encode X) (leOfHom f)) (Prefix.read_arrow X (leOfHom f))

/-- A strict isomorphism on simplicial sets over the ordinary base nerve. -/
def comparison (F : C ⥤ Cat.{u,u}) :
    nerve (Grothendieck F) ≅ relativeNerve (F ⋙ nerveFunctor) :=
  NatIso.ofComponents
    (fun d =>
      (show (nerve (Grothendieck F)).obj d ≃ (relativeNerve (F ⋙ nerveFunctor)).obj d from
        ⟨encode, decode, decode_encode, encode_decode⟩).toIso)
    (by
      intro d e a
      apply ConcreteCategory.hom_ext
      exact encode_restrict a.unop)

@[reassoc (attr := simp)]
theorem comparison_over (F : C ⥤ Cat.{u,u}) :
    (comparison F).hom ≫ relativeNerveProjection (F ⋙ nerveFunctor) =
      nerveMap (Grothendieck.forget F) := rfl

@[reassoc (attr := simp)]
theorem inverse_over (F : C ⥤ Cat.{u,u}) :
    (comparison F).inv ≫ nerveMap (Grothendieck.forget F) =
      relativeNerveProjection (F ⋙ nerveFunctor) := by
  rw [← comparison_over F, Iso.inv_hom_id_assoc]

end
end RSTT.OperadGeometry
