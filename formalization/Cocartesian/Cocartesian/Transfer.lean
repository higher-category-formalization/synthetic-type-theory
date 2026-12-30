import Cocartesian.Local

/-! Over the simplex, local lifts out of its initial vertex are Cartesian. -/

open CategoryTheory Limits Opposite SSet HigherToposTheory MonoidalCategory
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Dual

variable {X S : SSet.{u}} {p : X ⟶ S}

theorem initial {q : X ⟶ Δ[2]} {f : Δ[1] ⟶ X} {i : Fin 3}
    (hi : i ≠ 0) (hf : f ≫ q = stdSimplex.δ i) (hl : IsLocallyCartesianEdge q f) :
    IsCartesianEdge q f := by
  refine isCartesianEdge_of_isLocallyCartesianEdge_of_factor q f ?_ hl
  intro n c h
  rw [hf] at h ⊢
  let d := stdSimplex.σ.{u} (1 : Fin 2)
  have hd : stdSimplex.δ i ≫ d = 𝟙 _ := by
    fin_cases i
    · exact absurd rfl hi
    · exact stdSimplex.δ_comp_σ_self (i := (1 : Fin 2))
    · exact stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2))
  refine ⟨c ≫ d, ?_, by rw [← Category.assoc, h, hd]⟩
  have hlast := congrArg SSet.yonedaEquiv h
  rw [stdSimplexLastEdge_eq, ← SSet.yonedaEquiv_naturality] at hlast
  let a := (Fin.last (0 + n + 1)).castSucc
  let b := Fin.last (0 + n + 2)
  have ha : SSet.yonedaEquiv c a = 0 := by
    have hh := congrArg (fun x : Δ[2] _⦋1⦌ ↦ x 0) hlast
    fin_cases i
    · exact absurd rfl hi
    · exact hh
    · exact hh
  have hb : SSet.yonedaEquiv c b = SSet.yonedaEquiv (stdSimplex.δ.{u} i) 1 :=
    congrArg (fun x : Δ[2] _⦋1⦌ ↦ x 1) hlast
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  refine stdSimplex.ext _ _ fun j ↦ ?_
  change (SimplexCategory.δ i).toOrderHom ((SimplexCategory.σ 1).toOrderHom
    (SSet.yonedaEquiv c j)) = SSet.yonedaEquiv c j
  by_cases hj : j = b
  · rw [hj, hb]
    fin_cases i <;> rfl
  · have hja : j ≤ a := Fin.le_castSucc_iff.2 (lt_of_le_of_ne (Fin.le_last j) hj)
    have hx : SSet.yonedaEquiv c j = 0 :=
      le_antisymm ((stdSimplex.monotone_apply _ hja).trans ha.le) (Fin.zero_le _)
    rw [hx]
    fin_cases i <;> first | rfl | exact absurd rfl hi

/-- The HTT edge comparison in the homotopy category, without a
choice of representative for the endpoints in its statement. -/
def CartPair (p : X ⟶ S) (f g : Δ[1] ⟶ X) : Prop :=
  ∃ (x y z : X _⦋0⦌) (a : Edge x y) (b : Edge y z),
    SSet.yonedaEquiv.symm a.edge = f ∧ SSet.yonedaEquiv.symm b.edge = g ∧
      cartesianMorphisms p (homMk a ≫ homMk b)

theorem CartPair.atEdges {x y z : X _⦋0⦌} {a : Edge x y} {b : Edge y z}
    (h : CartPair p (SSet.yonedaEquiv.symm a.edge) (SSet.yonedaEquiv.symm b.edge)) :
    cartesianMorphisms p (homMk a ≫ homMk b) := by
  obtain ⟨x',y',z',a',b',ha,hb,h⟩ := h
  have h₁ := SSet.yonedaEquiv.symm.injective ha
  have h₂ := SSet.yonedaEquiv.symm.injective hb
  have ex := a'.src_eq.symm.trans ((congrArg _ h₁).trans a.src_eq)
  have ey := a'.tgt_eq.symm.trans ((congrArg _ h₁).trans a.tgt_eq)
  have ez := b'.tgt_eq.symm.trans ((congrArg _ h₂).trans b.tgt_eq)
  subst x' y' z'
  rwa [Edge.ext h₁, Edge.ext h₂] at h

theorem CartPair.long [S.Quasicategory] [InnerFibration p] (σ : Δ[2] ⟶ X)
    (h : CartPair p (stdSimplex.δ 2 ≫ σ) (stdSimplex.δ 0 ≫ σ)) :
    IsCartesianEdge p (stdSimplex.δ 1 ≫ σ) := by
  obtain ⟨t,rfl⟩ := SSet.yonedaEquiv.symm.surjective σ
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm] at h
  rw [stdSimplex.δ_comp_yonedaEquiv_symm]
  let a := Edge.mk' (X.δ 2 t)
  let b : Edge _ _ := Edge.mk (X.δ 0 t) (show _ = X.δ 0 (X.δ 2 t) from
    (ConcreteCategory.congr_hom (X.δ_comp_δ (show (0 : Fin 2) ≤ 1 by decide)) t).symm) rfl
  let c : Edge _ _ := Edge.mk (X.δ 1 t) (show _ = X.δ 1 (X.δ 2 t) from
    (ConcreteCategory.congr_hom (X.δ_comp_δ (show (1 : Fin 2) ≤ 1 by decide)) t).symm)
    (show _ = X.δ 0 (X.δ 0 t) from
      ConcreteCategory.congr_hom (X.δ_comp_δ (show (0 : Fin 2) ≤ 0 by decide)) t)
  have hh := h.atEdges (a := a) (b := b)
  rw [homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := a) (e₁₂ := b) (e₀₂ := c) t rfl rfl rfl)] at hh
  exact (cartesianMorphisms_homMk_iff c).1 hh

theorem CartPair.replaceFirst [S.Quasicategory] [InnerFibration p] {f g e : Δ[1] ⟶ X}
    (h : CartPair p f g) (hf : IsCartesianEdge p f) (he : IsCartesianEdge p e)
    (ht : stdSimplex.δ 0 ≫ e = stdSimplex.δ 0 ≫ f) (hb : e ≫ p = f ≫ p) :
    CartPair p e g := by
  obtain ⟨x,y,z,a,b,rfl,rfl,h⟩ := h
  obtain ⟨u,rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm] at ht
  let v : Edge (X.δ 1 u) y := Edge.mk u rfl ((SSet.yonedaEquiv.symm.injective ht).trans a.tgt_eq)
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at hb
  have hmap : (v.map p).edge = (a.map p).edge := SSet.yonedaEquiv.symm.injective hb
  have ha := (cartesianMorphisms_homMk_iff (p := p) a).2 hf
  have aux {w x y : S _⦋0⦌} (f : Edge w y) (g : Edge x y) (h : f.edge = g.edge) :
      ∃ t : HomotopyCategory.mk w ⟶ HomotopyCategory.mk x, t ≫ homMk g = homMk f := by
    have h₁ := f.src_eq.symm.trans ((congrArg _ h).trans g.src_eq)
    subst w
    exact ⟨𝟙 _, by rw [Edge.ext h, Category.id_comp]⟩
  obtain ⟨t,ht⟩ := aux (v.map p) (a.map p) hmap
  obtain ⟨r,hr,_⟩ := ha.exists_factorization (homMk v) t ht
  refine ⟨_,_,_,v,b,rfl,rfl,?_⟩
  rw [← hr, Category.assoc, cartesianMorphisms_comp_iff h]
  apply (cartesianMorphisms_comp_iff ha).1
  rw [hr]
  exact (cartesianMorphisms_homMk_iff v).2 he

end RSTT.Grothendieck.Dual

end

/-! Coordinates for a square of arrows varying from 01 to 12. -/

open CategoryTheory Limits Opposite SSet HigherToposTheory MonoidalCategory
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Dual

variable {X S : SSet.{u}} {p : X ⟶ S}

open CartesianMonoidalCategory

abbrev Sq : SSet.{u} := Δ[1] ⊗ Δ[1]
abbrev Box : SSet.{u} := Sq ⊗ Δ[1]

def pt (i : Fin 2) : Δ[1] _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

def row (j : Fin 2) : Δ[1] ⟶ Sq.{u} := lift (𝟙 _) (SSet.const (pt j))
def col (i : Fin 2) : Δ[1] ⟶ Sq.{u} := lift (SSet.const (pt i)) (𝟙 _)

def atPair (i j : Fin 2) : Δ[1] ⟶ Box.{u} :=
  lift (SSet.const (X := Δ[1]) (Y := Sq) (pt i, pt j)) (𝟙 _)

def grid (i : Fin 2) : Sq.{u} ⟶ Box := col i ▷ Δ[1]
def strip (j : Fin 2) : Sq.{u} ⟶ Box := row j ▷ Δ[1]

/-- In the dual argument, the arrow over (r,s) goes from r to 1+s. -/
def family : Box.{u} ⟶ Δ[2] where
  app n := ↾fun t ↦ stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ⟨fun i ↦ if (stdSimplex.objEquiv t.2).toOrderHom i = 0 then ((stdSimplex.objEquiv t.1.1).toOrderHom i).castSucc else ((stdSimplex.objEquiv t.1.2).toOrderHom i).succ, by
      intro i j hij
      have h0 := (stdSimplex.objEquiv t.1.1).toOrderHom.monotone hij
      have h1 := (stdSimplex.objEquiv t.1.2).toOrderHom.monotone hij
      have h2 := (stdSimplex.objEquiv t.2).toOrderHom.monotone hij
      have aux : ∀ (x y a b r s : Fin 2), x ≤ y → a ≤ b → r ≤ s →
          (if r = 0 then x.castSucc else a.succ) ≤
            (if s = 0 then y.castSucc else b.succ) := by decide
      exact aux _ _ _ _ _ _ h0 h1 h2⟩)
  naturality _ _ _ := by ext t; rfl

/-- The restriction to r = 1 factors over the edge 12. -/
def meet : Sq.{u} ⟶ Δ[1] where
  app n := ↾fun t ↦ stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ⟨fun i ↦ min ((stdSimplex.objEquiv t.1).toOrderHom i) ((stdSimplex.objEquiv t.2).toOrderHom i), fun _ _ h ↦
      min_le_min ((stdSimplex.objEquiv t.1).toOrderHom.monotone h)
        ((stdSimplex.objEquiv t.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := by ext t; rfl

theorem family_target : ι₁ ≫ family.{u} = snd _ _ ≫ stdSimplex.δ 0 := by
  ext n x
  apply stdSimplex.ext
  intro i
  rfl

theorem family12 : grid 1 ≫ family.{u} = meet ≫ stdSimplex.δ 0 := by
  ext n x
  apply stdSimplex.ext
  intro i
  change (if (stdSimplex.objEquiv x.2).toOrderHom i = 0 then (1 : Fin 3) else ((stdSimplex.objEquiv x.1).toOrderHom i).succ) =
    (SimplexCategory.δ (0 : Fin 3)).toOrderHom (min ((stdSimplex.objEquiv x.1).toOrderHom i) ((stdSimplex.objEquiv x.2).toOrderHom i))
  exact (show ∀ s t : Fin 2, (if t = 0 then (1 : Fin 3) else s.succ) =
    (SimplexCategory.δ (0 : Fin 3)).toOrderHom (min s t) by decide) _ _

theorem family01 : atPair 0 0 ≫ family.{u} = stdSimplex.δ 2 := by
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

theorem family02 : atPair 0 1 ≫ family.{u} = stdSimplex.δ 1 := by
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

end RSTT.Grothendieck.Dual

end

/-! Evaluation squares in the homotopy category. -/

open CategoryTheory Limits Opposite SSet HigherToposTheory MonoidalCategory
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Dual

variable {X S : SSet.{u}} {p : X ⟶ S}

open CartesianMonoidalCategory

def gen : Edge (X := Δ[1]) (pt.{u} 0) (pt 1) :=
  Edge.mk (SSet.yonedaEquiv (𝟙 _))
    (by apply stdSimplex.obj₀Equiv.injective; rfl) (by apply stdSimplex.obj₀Equiv.injective; rfl)

def line (f : Δ[1] ⟶ X) := gen.map f
def arr (f : Δ[1] ⟶ X) := homMk (line f)

theorem line_eq (f : Δ[1] ⟶ X) : SSet.yonedaEquiv.symm (line f).edge = f := by
  change SSet.yonedaEquiv.symm (f.app _ (SSet.yonedaEquiv (𝟙 _))) = f
  rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, Category.id_comp]

theorem cart_arr [S.Quasicategory] [InnerFibration p] (f : Δ[1] ⟶ X) :
    cartesianMorphisms p (arr f) ↔ IsCartesianEdge p f := by
  rw [arr, cartesianMorphisms_homMk_iff, line_eq]

theorem const_arr (x : X _⦋0⦌) :
    IsIso (arr (SSet.const x)) := by
  have aux {y z : X _⦋0⦌} (e : Edge y z) (he : e.edge = (Edge.id x).edge) : IsIso (homMk e) := by
    have hy := e.src_eq.symm.trans ((congrArg _ he).trans (Edge.id x).src_eq)
    have hz := e.tgt_eq.symm.trans ((congrArg _ he).trans (Edge.id x).tgt_eq)
    subst y z
    rw [Edge.ext he, HomotopyCategory.homMk_id]
    infer_instance
  apply aux
  change (SSet.const x).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) = _
  change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = _
  rw [Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]
  rfl

theorem map_arr (f : Δ[1] ⟶ X) (p : X ⟶ S) :
    (mapHomotopyCategory p).map (arr f) = arr (f ≫ p) := rfl

theorem vertical {f : Δ[1] ⟶ X} (p : X ⟶ S) (x : S _⦋0⦌)
    (h : f ≫ p = SSet.const x) : IsIso ((mapHomotopyCategory p).map (arr f)) := by
  change IsIso (arr (f ≫ p))
  rw [h]
  exact const_arr x

def diag : Δ[1] ⟶ Sq.{u} := lift (𝟙 _) (𝟙 _)

theorem comm (F : Sq ⟶ X) :
    arr (row 0 ≫ F) ≫ arr (col 1 ≫ F) = arr (col 0 ≫ F) ≫ arr (row 1 ≫ F) := by
  let c₁ : (line (row 0)).CompStruct (line (col 1)) (line diag) :=
    Edge.CompStruct.mk (SSet.yonedaEquiv (lift (stdSimplex.σ 1) (stdSimplex.σ 0)))
      (by apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl)
      (by apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl)
      (by apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl)
  let c₂ : (line (col 0)).CompStruct (line (row 1)) (line diag) :=
    Edge.CompStruct.mk (SSet.yonedaEquiv (lift (stdSimplex.σ 0) (stdSimplex.σ 1)))
      (by apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl)
      (by apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl)
      (by apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl)
  exact (homMk_comp_homMk (c₁.map F)).trans (homMk_comp_homMk (c₂.map F)).symm

end RSTT.Grothendieck.Dual

end

/-! The side of the chosen square above the vertex 1 is invertible. -/

open CategoryTheory Limits Opposite SSet HigherToposTheory MonoidalCategory
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Dual

variable {X S : SSet.{u}} {p : X ⟶ S}

open CartesianMonoidalCategory

theorem row_zero_meet : row 0 ≫ meet.{u} = SSet.const (pt 0) := by
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

theorem sideIso {Y : SSet.{u}} {p : Y ⟶ Δ[1]} (hp : IsCartesianFibration p)
    (F : Sq ⟶ Y) (e : F ≫ p = meet)
    (h₁ : IsLocallyCartesianEdge p (col 0 ≫ F))
    (h₂ : IsLocallyCartesianEdge p (col 1 ≫ F))
    (h₃ : IsLocallyCartesianEdge p (row 1 ≫ F)) :
    IsIso (arr (row 0 ≫ F)) := by
  have := hp.innerFibration
  have h (f : Δ[1] ⟶ Y) (hf : IsLocallyCartesianEdge p f) :
      cartesianMorphisms p (arr f) :=
    (cart_arr _).2 (hp.isCartesianEdge_of_isLocallyCartesianEdge hf)
  refine (isIso_iff_cartesianMorphisms (p := p) _).2
    ⟨?_, vertical p (pt 0) (by rw [Category.assoc, e, row_zero_meet])⟩
  apply (cartesianMorphisms_comp_iff (h _ h₂)).1
  exact (comm F).symm ▸ (cartesianMorphisms_comp_iff (h _ h₃)).2 (h _ h₁)

theorem rightIso {q : X ⟶ Δ[2]} (hp : IsLocallyCartesianFibration q)
    (F : Sq ⟶ X) (e : F ≫ q = meet ≫ stdSimplex.δ 0)
    (h₁ : IsLocallyCartesianEdge q (col 0 ≫ F))
    (h₂ : IsLocallyCartesianEdge q (col 1 ≫ F))
    (h₃ : IsLocallyCartesianEdge q (row 1 ≫ F)) :
    IsIso (arr (row 0 ≫ F)) := by
  let i := stdSimplex.δ.{u} (0 : Fin 3)
  let G := pullback.lift F meet e
  let π := pullback.fst q i
  let v := pullback.snd q i
  have h (f : Δ[1] ⟶ Sq) (hf : IsLocallyCartesianEdge q (f ≫ F)) :
      IsLocallyCartesianEdge v (f ≫ G) := by
    rw [isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback q i),
      Category.assoc, pullback.lift_fst]
    exact hf
  have := sideIso (hp.2 i) G (pullback.lift_snd _ _ _) (h _ h₁) (h _ h₂) (h _ h₃)
  have him : IsIso (arr ((row 0 ≫ G) ≫ π)) :=
    (mapHomotopyCategory π).map_isIso (arr (row 0 ≫ G))
  rw [Category.assoc, pullback.lift_fst] at him
  exact him

/-- Vertical local lifts are globally Cartesian, using a degenerate
lift into the same target. -/
theorem degenerate [S.Quasicategory] [InnerFibration p] {e : Δ[1] ⟶ X}
    (x : S _⦋0⦌) (h : e ≫ p = SSet.const x) (he : IsLocallyCartesianEdge p e) :
    IsCartesianEdge p e := by
  let y := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)
  apply isCartesianEdge_of_isLocallyCartesianEdge_of_isCartesianEdge he
    (isPCartesianEdge_const p y)
  · rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero]
    exact SSet.yonedaEquiv.symm_apply_apply _
  · rw [SSet.const_comp, h]
    congr 1
    rw [← SSet.yonedaEquiv_comp, Category.assoc, h, SSet.comp_const, SSet.yonedaEquiv_const]

theorem cartSide [S.Quasicategory] [InnerFibration p] (F : Sq ⟶ X)
    (h₁ : IsCartesianEdge p (col 0 ≫ F)) (h₂ : IsCartesianEdge p (col 1 ≫ F))
    (h₃ : IsCartesianEdge p (row 1 ≫ F)) : cartesianMorphisms p (arr (row 0 ≫ F)) := by
  apply (cartesianMorphisms_comp_iff ((cart_arr _).2 h₂)).1
  exact (comm F).symm ▸ (cartesianMorphisms_comp_iff ((cart_arr _).2 h₃)).2 ((cart_arr _).2 h₁)

end RSTT.Grothendieck.Dual

end

/-!
# Coherent local lifting implies triangle closure

Use the square of arrows (r,s) ↦ (r → 1+s) after base change along
a triangle. All comparisons are in the homotopy category of the
pullback. The test for being Cartesian still uses the full simplicial
condition.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory MonoidalCategory
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Dual

variable {X S : SSet.{u}} {p : X ⟶ S}

open CartesianMonoidalCategory

theorem grid_col (r s : Fin 2) : col s ≫ grid.{u} r = atPair r s := by
  apply SSet.yonedaEquiv.injective
  apply Prod.ext
  · apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  · rfl

theorem strip_col (r s : Fin 2) : col r ≫ strip.{u} s = atPair r s := by
  apply SSet.yonedaEquiv.injective
  apply Prod.ext
  · apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  · rfl

theorem grid_top (r : Fin 2) (g : Δ[1] ⟶ X) {l : Box ⟶ X} (ht : ι₁ ≫ l = snd _ _ ≫ g) :
    row 1 ≫ grid r ≫ l = g := by
  change ι₁ ≫ col r ▷ _ ≫ l = _
  rw [ι₁_comp_assoc, ht, ← Category.assoc]
  exact Category.id_comp _

theorem strip_top (s : Fin 2) (g : Δ[1] ⟶ X) {l : Box ⟶ X} (ht : ι₁ ≫ l = snd _ _ ≫ g) :
    row 1 ≫ strip s ≫ l = SSet.const (g.app _ (pt s)) := by
  change ι₁ ≫ row s ▷ _ ≫ l = _
  rw [ι₁_comp_assoc, ht, ← Category.assoc]
  exact SSet.const_comp (pt s) g

theorem family11 : atPair 1 0 ≫ family.{u} =
    SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) := by
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

theorem family_left : col 0 ≫ ι₀ ≫ family.{u} =
    SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) := by
  apply SSet.yonedaEquiv.injective
  refine stdSimplex.ext _ _ fun i ↦ ?_
  fin_cases i <;> rfl

theorem CartPair.tail {e g : Δ[1] ⟶ X} (h : CartPair p e g) :
    ∃ (z : X _⦋0⦌) (c : Edge (e.app (op ⦋0⦌) (pt 1)) z), cartesianMorphisms p (arr e ≫ homMk c) := by
  obtain ⟨x,y,z,a,b,ha,_,h⟩ := h
  have he := SSet.yonedaEquiv.symm.injective ((line_eq e).trans ha.symm)
  have hx := a.src_eq.symm.trans ((congrArg _ he.symm).trans (line e).src_eq)
  have hy := a.tgt_eq.symm.trans ((congrArg _ he.symm).trans (line e).tgt_eq)
  subst x y
  exact ⟨_,b,by rwa [arr, Edge.ext he]⟩

theorem leftSide [S.Quasicategory] [InnerFibration p] (F : Sq ⟶ X) {g : Δ[1] ⟶ X}
    (hγ : cartesianMorphisms p (arr (row 0 ≫ F)))
    (hδ : IsIso (arr (col 1 ≫ F)))
    (hb : CartPair p (row 1 ≫ F) g)
    (hvert : IsIso ((mapHomotopyCategory p).map (arr (col 0 ≫ F)))) :
    IsIso (arr (col 0 ≫ F)) := by
  obtain ⟨z,c,hbc⟩ := hb.tail
  apply overlap _ _ _ ?_ hbc hvert
  exact (comm F) ▸ (cartesianMorphisms_comp_iff ((isIso_iff_cartesianMorphisms (p := p) _).1 hδ).1).2 hγ

theorem alongBottom [S.Quasicategory] [InnerFibration p] (F : Sq ⟶ X)
    (h₁ : IsCartesianEdge p (col 0 ≫ F)) (h₂ : IsCartesianEdge p (row 1 ≫ F)) :
    CartPair p (row 0 ≫ F) (col 1 ≫ F) := by
  refine ⟨_,_,_,line (row 0 ≫ F),line (col 1 ≫ F),line_eq _,line_eq _,?_⟩
  exact (comm F).symm ▸ (cartesianMorphisms_comp_iff ((cart_arr _).2 h₂)).2 ((cart_arr _).2 h₁)

theorem alongLeft [S.Quasicategory] [InnerFibration p] (F : Sq ⟶ X)
    (h₁ : IsIso (arr (row 0 ≫ F))) (h₂ : IsCartesianEdge p (col 1 ≫ F)) :
    CartPair p (col 0 ≫ F) (row 1 ≫ F) := by
  refine ⟨_,_,_,line (col 0 ≫ F),line (row 1 ≫ F),line_eq _,line_eq _,?_⟩
  exact (comm F) ▸ (cartesianMorphisms_comp_iff ((cart_arr _).2 h₂)).2
    ((isIso_iff_cartesianMorphisms (p := p) _).1 h₁).1

theorem grid_bot (i : Fin 2) (l : Box ⟶ X) :
    row 0 ≫ grid i ≫ l = col i ≫ ι₀ ≫ l := ι₀_comp_assoc _ _

theorem strip_bot (i : Fin 2) (l : Box ⟶ X) :
    row 0 ≫ strip i ≫ l = row i ≫ ι₀ ≫ l := ι₀_comp_assoc _ _

/-- The chosen lift over 01 followed by the input edge over 12 is
Cartesian. The square at t=0 controls its vertical comparison with
the chosen lift over 02. -/
theorem pair {q : X ⟶ Δ[2]} [InnerFibration q] (hp : IsLocallyCartesianFibration q)
    (g : Δ[1] ⟶ X) (hg : IsLocallyCartesianEdge q g)
    (l : Box ⟶ X) (ht : ι₁ ≫ l = snd _ _ ≫ g) (hb : l ≫ q = family)
    (hl : ∀ i j, IsLocallyCartesianEdge q (atPair i j ≫ l)) :
    IsCartesianEdge q (atPair 0 0 ≫ l) ∧ CartPair q (atPair 0 0 ≫ l) g := by
  have h01 := initial (i := 2) (by decide) (by rw [Category.assoc, hb, family01]) (hl 0 0)
  have h02 := initial (i := 1) (by decide) (by rw [Category.assoc, hb, family02]) (hl 0 1)
  have h11 := degenerate (stdSimplex.obj₀Equiv.symm (1 : Fin 3))
    (by rw [Category.assoc, hb, family11]) (hl 1 0)
  have hd : IsIso (arr (col 1 ≫ ι₀ ≫ l)) := by
    rw [← grid_bot]
    apply rightIso hp (grid 1 ≫ l)
    · rw [Category.assoc, hb, family12]
    · rw [← Category.assoc, grid_col]
      exact hl 1 0
    · rw [← Category.assoc, grid_col]
      exact hl 1 1
    · rwa [grid_top _ g ht]
  have hc : cartesianMorphisms q (arr (row 0 ≫ ι₀ ≫ l)) := by
    rw [← strip_bot]
    apply cartSide (strip 0 ≫ l)
    · rwa [← Category.assoc, strip_col]
    · rwa [← Category.assoc, strip_col]
    · rw [strip_top _ g ht]
      exact isPCartesianEdge_const _ _
  have hbc := alongBottom (p := q) (strip 1 ≫ l)
    (by rwa [← Category.assoc, strip_col])
    (by rw [strip_top _ g ht]; exact isPCartesianEdge_const _ _)
  rw [strip_bot] at hbc
  have iso := leftSide _ hc hd hbc (vertical q (stdSimplex.obj₀Equiv.symm (0 : Fin 3))
    (by rw [Category.assoc, Category.assoc, hb, family_left]))
  refine ⟨h01, ?_⟩
  have hv := alongLeft (p := q) (grid 0 ≫ l) (by rwa [grid_bot])
    (by rwa [← Category.assoc, grid_col])
  rwa [grid_top _ g ht, ← Category.assoc, grid_col] at hv

theorem simplex {q : X ⟶ Δ[2]} [InnerFibration q] (h : Selection q)
    (σ : Δ[2] ⟶ X) (hs : σ ≫ q = 𝟙 _)
    (hf : IsLocallyCartesianEdge q (stdSimplex.δ 2 ≫ σ))
    (hg : IsLocallyCartesianEdge q (stdSimplex.δ 0 ≫ σ)) :
    IsLocallyCartesianEdge q (stdSimplex.δ 1 ≫ σ) := by
  let g := stdSimplex.δ (0 : Fin 3) ≫ σ
  have hq : g ≫ q = stdSimplex.δ 0 := by rw [Category.assoc, hs, Category.comp_id]
  obtain ⟨l,ht,hb,hl⟩ := h Sq family (snd _ _ ≫ g)
    (by rw [Category.assoc, hq, family_target])
  obtain ⟨he,hh⟩ := pair h.pointwise g hg l ht hb (fun i j ↦ hl (pt i, pt j))
  apply IsCartesianEdge.isLocallyCartesianEdge
  apply CartPair.long
  have hf' : (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ q = stdSimplex.δ 2 := by
    rw [Category.assoc, hs, Category.comp_id]
  apply hh.replaceFirst he (initial (by decide) hf' hf)
  · have hi : stdSimplex.δ (0 : Fin 2) ≫ atPair 0 0 =
        stdSimplex.δ 1 ≫ col.{u} 0 ≫ ι₁ := by
      apply SSet.yonedaEquiv.injective
      apply Prod.ext
      · apply Prod.ext <;> apply stdSimplex.obj₀Equiv.injective <;> rfl
      · apply stdSimplex.obj₀Equiv.injective; rfl
    rw [← Category.assoc, ← Category.assoc, hi]
    simp only [Category.assoc, ht]
    change _ = stdSimplex.δ 1 ≫ stdSimplex.δ 0 ≫ σ
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rfl
  · rw [hf', Category.assoc, hb, family01]

end RSTT.Grothendieck.Dual

end

/-! A quasicategorical counterpart of LICS 2026, Theorem 26. -/

open CategoryTheory Limits Opposite SSet HigherToposTheory MonoidalCategory
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- Restrict the choice to a varying triangle, apply the square
argument there, then forget the pullback. -/
theorem Dual.Selection.closed [InnerFibration p] (h : Dual.Selection p)
    (σ : Δ[2] ⟶ X)
    (hf : IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ))
    (hg : IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ σ)) :
    IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ) := by
  have pb := IsPullback.of_hasPullback p (σ ≫ p)
  let τ := pullback.lift σ (𝟙 _) (Category.id_comp (σ ≫ p)).symm
  have fac (i : Fin 3) :
      IsLocallyCartesianEdge (pullback.snd p (σ ≫ p)) (stdSimplex.δ i ≫ τ) ↔
        IsLocallyCartesianEdge p (stdSimplex.δ i ≫ σ) := by
    rw [isLocallyCartesianEdge_iff_of_isPullback pb, Category.assoc, pullback.lift_fst]
  exact (fac 1).1 (Dual.simplex (h.baseChange pb) τ (pullback.lift_snd _ _ _)
    ((fac 2).2 hf) ((fac 0).2 hg))

theorem Coherent.closed [InnerFibration p] (h : Coherent p) : Closed p := by
  have := oppositeInner p
  exact Dual.Selection.closed h

/-- A coherent choice promotes every local lift to a cocartesian edge. -/
theorem Coherent.global [InnerFibration p] (h : Coherent p)
    {e : Δ[1] ⟶ X} (he : Local p e) : IsCocartesianEdge p e :=
  he.global h.pointwise h.closed

/-- The resulting total projection is a cocartesian fibration. -/
theorem Coherent.cocartesian [InnerFibration p] (h : Coherent p) :
    IsCocartesianFibration p :=
  h.pointwise.iff_closed.mpr h.closed

end RSTT.Grothendieck

end
