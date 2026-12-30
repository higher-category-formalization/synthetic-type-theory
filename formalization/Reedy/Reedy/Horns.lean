module

public import LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

@[expose] public section

/-!
# From initial vertices to left horns by gluing faces

Write U(S) for the union of the codimension-one faces omitting the
vertices in S. If a < b with a outside S and b in S, the inclusion of
the initial vertex into U(S) is built using pushouts and cancellation.
Hold a,b fixed and attach the faces indexed by S minus b one at a time.
Each attaching intersection has the same property in one lower dimension.
-/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial
open LeanFormalizations.CompleteSegalSpaces

namespace RSTT.Simplicial.Transfer.Reedy
namespace LeftHorns
universe u

variable {n : ℕ}

def faces (S : Finset (Fin (n + 1))) : (Δ[n] : SSet.{u}).Subcomplex :=
  ⨆ i ∈ S, stdSimplex.face {i}ᶜ

theorem mem_faces {d : ℕ} (S : Finset (Fin (n + 1))) (z : (Δ[n] : SSet.{u}) _⦋d⦌) :
    z ∈ (faces S).obj _ ↔ ∃ i ∈ S, ∀ j, z j ≠ i := by
  simp [faces]

theorem insert_face (i : Fin (n + 2)) (S : Finset (Fin (n + 2))) :
    faces.{u} (insert i S) = faces S ⊔ Subcomplex.range (stdSimplex.δ i) := by
  rw [stdSimplex.range_δ, sup_comm]
  exact Finset.iSup_insert i S (fun j => stdSimplex.face {j}ᶜ)

def lower (i : Fin (n + 2)) (S : Finset (Fin (n + 2))) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun j => i.succAbove j ∈ S)

@[simp] theorem mem_lower (i : Fin (n + 2)) (S : Finset (Fin (n + 2))) (j : Fin (n + 1)) :
    j ∈ lower i S ↔ i.succAbove j ∈ S := by simp [lower]

theorem cut (i : Fin (n + 2)) (S : Finset (Fin (n + 2))) (hi : i ∉ S) :
    (faces.{u} S).preimage (stdSimplex.δ i) = faces (lower i S) := by
  ext d z
  refine (mem_faces S (d := d.unop.len) ((stdSimplex.δ i).app d z)).trans
    (Iff.trans ?_ (mem_faces (lower i S) (d := d.unop.len) z).symm)
  simp only [mem_lower]
  constructor
  · rintro ⟨k,hk,hz⟩
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq (show k ≠ i by rintro rfl; exact hi hk)
    exact ⟨l,hk,fun j h => hz j (congrArg i.succAbove h)⟩
  · rintro ⟨l,hl,hz⟩
    exact ⟨_,hl,fun j h => hz j (Fin.succAbove_right_injective (p := i) h)⟩

theorem horn_faces (k : Fin (n + 1)) :
    SSet.horn.{u} n k = faces {k}ᶜ := by
  ext d z
  refine (mem_horn_iff_notMem_range (d := d.unop.len) z k).trans
    (Iff.trans ?_ (mem_faces {k}ᶜ (d := d.unop.len) z).symm)
  simp [Set.mem_range]

section Attach
variable {X Y : SSet.{u}} (i : X ⟶ Y) (A : Y.Subcomplex)

def along : (A.preimage i).toSSet ⟶ A.toSSet where
  app j := TypeCat.ofHom fun z => ⟨i.app j z.val,z.property⟩
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    change i.app e (X.map f z.val) = Y.map f (i.app d z.val)
    exact ConcreteCategory.congr_hom (i.naturality f) z.val

def includeOld := Subcomplex.homOfLE (show A ≤ A ⊔ Subcomplex.range i from le_sup_left)

theorem attach [Mono i] :
    IsPushout (along i A) (A.preimage i).ι (includeOld i A)
      (Subcomplex.lift i (show Subcomplex.range i ≤ A ⊔ Subcomplex.range i from le_sup_right)) := by
  apply IsPushout.of_forall_isPushout_app
  intro d
  apply Types.isPushout_of_isPullback_of_mono (k := (A ⊔ Subcomplex.range i).ι.app d)
    (r' := A.ι.app d) (b' := i.app d) _ rfl rfl
  · apply Set.eq_univ_of_forall
    intro z
    rcases z.property with h | ⟨x,hx⟩
    · exact Or.inl ⟨⟨z.val,h⟩,rfl⟩
    · exact Or.inr ⟨x,Subtype.ext hx⟩
  · exact fun _ _ _ _ h => (mono_iff_injective _).mp (inferInstanceAs (Mono (i.app d))) h
  · apply (Types.isPullback_iff _ _ _ _).mpr
    refine ⟨rfl,fun _ _ h => Subtype.ext h.2,?_⟩
    intro x y e
    change x.val = i.app d y at e
    have h : i.app d y ∈ A.obj d := e ▸ x.property
    exact ⟨⟨y,h⟩,Subtype.ext e.symm,rfl⟩

end Attach

variable (P : MorphismProperty SSet.{u}) [P.IsMultiplicative] [P.RespectsIso]
  [P.IsStableUnderCobaseChange]

def ContainsVertex (P : MorphismProperty SSet.{u}) (A : (Δ[n] : SSet.{u}).Subcomplex) :=
  ∃ j : (Δ[0] : SSet.{u}) ⟶ A, P j ∧ j ≫ A.ι = horizontalInitialVertex n

omit [P.IsStableUnderCobaseChange] in
theorem first (hi : ∀ k, P (horizontalInitialVertex k)) (b : Fin (n + 2)) (hb : 0 < b) :
    ContainsVertex P (faces {b}) := by
  have he : faces.{u} {b} = stdSimplex.face {b}ᶜ := by simp [faces]
  rw [he]
  let e := stdSimplex.faceSingletonComplIso.{u} b
  refine ⟨horizontalInitialVertex n ≫ e.hom,
    P.comp_mem _ _ (hi n) (P.of_isIso _),?_⟩
  rw [Category.assoc, stdSimplex.faceSingletonComplIso_hom_ι]
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
  rw [← Functor.map_comp]
  apply congrArg stdSimplex.map
  apply SimplexCategory.Hom.ext_zero_left
  exact Fin.succAbove_of_castSucc_lt b 0 hb

omit [P.RespectsIso] in
theorem nextFace {i : Fin (n + 2)} {S : Finset (Fin (n + 2))} (hi : i ∉ S)
    (h : ContainsVertex P (faces S)) (t : P (faces (lower i S)).ι) :
    ContainsVertex P (faces (insert i S)) := by
  rw [insert_face]
  obtain ⟨j,hj,e⟩ := h
  rw [← cut i S hi] at t
  have hold : P (includeOld (stdSimplex.δ i) (faces S)) :=
    P.of_isPushout (attach _ _) t
  exact ⟨j ≫ _,P.comp_mem _ _ hj hold,(Category.assoc _ _ _).trans e⟩

variable (vertex : ∀ k, P (horizontalInitialVertex k))
  (cancel : ∀ ⦃X Y Z : SSet.{u}⦄ (i : X ⟶ Y) (j : Y ⟶ Z), [Mono j] → P i → P (i ≫ j) → P j)

include vertex cancel in
omit [P.RespectsIso] [P.IsStableUnderCobaseChange] [P.IsMultiplicative] in
theorem finish {A : (Δ[n] : SSet.{u}).Subcomplex} (h : ContainsVertex P A) : P A.ι := by
  obtain ⟨j,hj,e⟩ := h
  apply cancel j A.ι hj
  rw [e]
  exact vertex n

include vertex cancel in
theorem initial (S : Finset (Fin (n + 1))) (a b : Fin (n + 1))
    (ha : a ∉ S) (hb : b ∈ S) (hab : a < b) : ContainsVertex P (faces S) := by
  induction n with
  | zero => exact False.elim (by omega)
  | succ n ih =>
    induction S using Finset.strongInductionOn with
    | _ S recS =>
      by_cases h : ∃ i ∈ S, i ≠ b
      · obtain ⟨i,hi,hne⟩ := h
        let T := S.erase i
        have ha' : a ∉ T := fun e => ha (Finset.mem_of_mem_erase e)
        have hb' : b ∈ T := Finset.mem_erase.mpr ⟨Ne.symm hne,hb⟩
        have old := recS T (Finset.erase_ssubset hi) ha' hb'
        obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq (show a ≠ i by rintro rfl; exact ha hi)
        obtain ⟨r,hr⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
        have hlt : l < r := (Fin.strictMono_succAbove i).lt_iff_lt.mp (by simpa [hl,hr])
        have edge := ih (lower i T) l r (by simpa [hl]) (by simpa [hr]) hlt
        rw [← Finset.insert_erase hi]
        exact nextFace P (Finset.notMem_erase i S) old (finish P vertex cancel edge)
      · have e : S = {b} := by
          ext x
          rw [Finset.mem_singleton]
          exact ⟨fun hx => by_contra (fun hn => h ⟨x,hx,hn⟩),fun hx => hx.symm ▸ hb⟩
        rw [e]
        exact first P vertex b ((Fin.zero_le a).trans_lt hab)

include vertex cancel in
theorem left (k : Fin (n + 2)) (hk : k < Fin.last (n + 1)) :
    P (SSet.horn (n + 1) k).ι := by
  rw [horn_faces]
  exact finish P vertex cancel
    (initial P vertex cancel _ k (Fin.last (n + 1)) (by simp) (by simp [hk.ne']) hk)

end LeftHorns
end RSTT.Simplicial.Transfer.Reedy
