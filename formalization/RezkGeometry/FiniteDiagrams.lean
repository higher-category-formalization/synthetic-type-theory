import RezkComparison
import Reedy.Delta
import ReedyModel.Parameter.Spine

/-! Finite diagrams of a morphism with independent left and right inverses.
All comparisons retain an arbitrary bisimplicial parameter W. -/
open CategoryTheory Opposite
open LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison
open scoped Simplicial

namespace RSTT.Simplicial.Split.Parameter.Pasting.Finite
open Transfer Double Families Transfer.Reedy
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option maxRecDepth 4096

section Base

variable {W V X : Double.{u}} {K L : SSet.{u}}

abbrev geom (K : SSet.{u}) := dataOf (verticallyDiscrete.obj K)
abbrev lift (i : K ⟶ L) : Hom (geom K) (geom L) :=
  raw (CategoryTheory.Functor.uncurry.map (verticallyDiscrete.map i))

abbrev Pow (X : Double.{u}) := Double.power (geom Weight.E.{u}) X

/-- The two reverse edges are independent. Each long edge is prescribed. -/
structure Data (W X : Double.{u}) where
  e : Path W X
  l : Hom (prod W Triangle) X
  r : Hom (prod W Triangle) X
  l01 : l.comp (base W (hornIn.comp Pasting.bottom)) = e
  l02 : l.comp (base W (rimIn.comp long)) = (src e).comp (fst W Line)
  r12 : r.comp (base W (hornIn.comp side)) = e
  r02 : r.comp (base W (rimIn.comp long)) = (tgt e).comp (fst W Line)

namespace Data

@[ext] theorem ext {a b : Data W X} (e : a.e = b.e) (l : a.l = b.l) (r : a.r = b.r) : a = b := by
  cases a
  cases b
  congr

variable (d : Data W X)

def pull (g : Hom V W) : Data V X where
  e := d.e.comp (over g Line)
  l := d.l.comp (over g Triangle)
  r := d.r.comp (over g Triangle)
  l01 := congrArg (fun f => Hom.comp f (over g Line)) d.l01
  l02 := congrArg (fun f => Hom.comp f (over g Line)) d.l02
  r12 := congrArg (fun f => Hom.comp f (over g Line)) d.r12
  r02 := congrArg (fun f => Hom.comp f (over g Line)) d.r02

abbrev l12 : Path W X := d.l.comp (base W (hornIn.comp side))
abbrev r01 : Path W X := d.r.comp (base W (hornIn.comp Pasting.bottom))

theorem src_l12 : src d.l12 = tgt d.e :=
  congrArg (fun p : Path W X => tgt p) d.l01
theorem tgt_l12 : tgt d.l12 = src d.e :=
  congrArg (fun p : Path W X => tgt p) d.l02
theorem src_r01 : src d.r01 = tgt d.e :=
  congrArg (fun p : Path W X => src p) d.r02
theorem tgt_r01 : tgt d.r01 = src d.e :=
  congrArg (fun p : Path W X => src p) d.r12

end Data

/-- Transport actual shape coordinates to the vertically discrete standard simplex. -/
def cell (d : ℕ) : Double.Equiv (horiz (shape (simplex d))) (geom (Δ[d] : SSet.{u})) where
  hom := {
    app {_m _n} x := encode ((Simplex.iso d).inv.app x)
    nat i _ x := congrArg encode ((Simplex.iso d).inv.nat i x) }
  inv := {
    app {_m _n} x := (Simplex.iso d).toMap.app (decode x)
    nat i _ x := (Simplex.iso d).toMap.nat i (decode x) }
  left x := (Simplex.iso d).right x
  right x := (congrArg encode ((Simplex.iso d).left (decode x))).trans (encode_decode x)

/-- Compare Δ[0] with the point used by the split interpretation. -/
def point : Double.Equiv Families.one (geom (Δ[0] : SSet.{u})) where
  hom := {
    app {_m _n} _ := encode ⟨fun _ => 0,fun _ => le_rfl⟩
    nat _ _ _ := rfl }
  inv := Families.unique _
  left _ := rfl
  right {m _n} x := by
    apply SSet.stdSimplex.ext
    intro j
    exact (show ∀ i k : Fin 1, i = k by decide) _ _

end Base

section Faces

private theorem face (i : Fin 3) (j : Transfer.Arrow 1 2)
    (h : ∀ k, (SimplexCategory.δ i).toOrderHom k = j k)
    (a : Map (shape (simplex 1)) (shape (simplex 2)))
    (w : a.comp (Simplex.iso 1).toMap = (Simplex.iso 2).toMap.comp (coface j)) :
    (cell.{u} 2).inv.comp (lift (SSet.stdSimplex.δ i)) =
      (horizontal a).comp (cell 1).inv := by
  apply Hom.ext
  intro m _n x
  change Simplex.encode (decode ((SSet.stdSimplex.δ i).app (op ⦋m⦌) x)) =
    a.app (Simplex.encode (decode x))
  have p : decode ((SSet.stdSimplex.δ i).app (op ⦋m⦌) x) = j.comp (decode x) :=
    Transfer.Arrow.ext fun t => h (decode x t)
  rw [p]
  exact congrArg (fun b => Map.app b (decode x)) w.symm

theorem face01 :
    (cell.{u} 2).inv.comp (lift (SSet.stdSimplex.δ (2 : Fin 3))) =
      (hornIn.comp Pasting.bottom).comp (cell 1).inv :=
  face 2 e01 (by decide) _ bottom_eq

theorem face02 :
    (cell.{u} 2).inv.comp (lift (SSet.stdSimplex.δ (1 : Fin 3))) =
      (rimIn.comp long).comp (cell 1).inv :=
  face 1 e02 (by decide) _ diag_eq

theorem face12 :
    (cell.{u} 2).inv.comp (lift (SSet.stdSimplex.δ (0 : Fin 3))) =
      (hornIn.comp side).comp (cell 1).inv :=
  face 0 e12 (by decide) _ right_eq

theorem at_start : (cell.{u} 1).inv.comp (lift Weight.src) = start.comp point.inv := by
  apply Hom.ext
  intro m _n x
  let a := decode (n := 0) x
  have h : decode (Weight.src.app (op ⦋m⦌) x) =
      (Transfer.Arrow.vertex (0 : Fin 2)).comp a :=
    Transfer.Arrow.ext fun i => (show ∀ t : Fin 1,
      (SimplexCategory.δ (1 : Fin 2)).toOrderHom t = 0 by decide) (a i)
  change Simplex.encode (decode (Weight.src.app (op ⦋m⦌) x)) = _
  rw [h,Simplex.encode_nat]
  exact Subtype.ext (congrArg Interpretation.Val.atom (Interval.pull_zero a))

theorem at_finish : (cell.{u} 1).inv.comp (lift Weight.tgt) = finish.comp point.inv := by
  apply Hom.ext
  intro m _n x
  let a := decode (n := 0) x
  have h : decode (Weight.tgt.app (op ⦋m⦌) x) =
      (Transfer.Arrow.vertex (1 : Fin 2)).comp a :=
    Transfer.Arrow.ext fun i => (show ∀ t : Fin 1,
      (SimplexCategory.δ (0 : Fin 2)).toOrderHom t = 1 by decide) (a i)
  change Simplex.encode (decode (Weight.tgt.app (op ⦋m⦌) x)) = _
  rw [h,Simplex.encode_nat]
  exact Subtype.ext (congrArg Interpretation.Val.atom (Interval.pull_last a))

end Faces

section Adj

variable {W V X : Double.{u}} {K L : SSet.{u}}

/-- Turn the weight into the source of a map of simplicial sets. W is retained
in the power, so arbitrary vertical parameters survive the transposition. -/
abbrev test (W X : Double.{u}) := rowZero.obj (obj (Double.power W X))

private def flip (W V : Double.{u}) : Hom (prod W V) (prod V W) :=
  ⟨fun x => (x.2,x.1),fun _ _ _ => rfl⟩

private def convert (K : SSet.{u}) (W X : Double.{u}) :
    Hom (prod W (geom K)) X ≃ (verticallyDiscrete.obj K ⟶ obj (Double.power W X)) where
  toFun f := express (Z := verticallyDiscrete.obj K) (curry (f.comp (flip (geom K) W)))
  invFun g := (uncurry (extract g)).comp (flip _ _)
  left_inv f := by
    change (uncurry (curry (f.comp (flip (geom K) W)))).comp (flip W (geom K)) = _
    rw [uncurry_curry]
    rfl
  right_inv g := by
    change express (Z := verticallyDiscrete.obj K) (curry (uncurry (extract g))) = _
    rw [curry_uncurry,full]

def adjunct (K : SSet.{u}) (W X : Double.{u}) :
    Hom (prod W (geom K)) X ≃ (K ⟶ test W X) :=
  (convert K W X).trans (verticallyDiscreteAdjRowZero.homEquiv _ _)

theorem adjunct_pre (i : K ⟶ L) (f : Hom (prod W (geom L)) X) :
    adjunct K W X (f.comp (base W (lift i))) = i ≫ adjunct L W X f := by
  change verticallyDiscreteAdjRowZero.homEquiv K (obj (Double.power W X)) ((convert K W X) (f.comp (base W (lift i)))) =
    i ≫ verticallyDiscreteAdjRowZero.homEquiv L (obj (Double.power W X)) ((convert L W X) f)
  rw [← verticallyDiscreteAdjRowZero.homEquiv_naturality_left]
  apply congrArg
  have h := curry_pre (lift i) (f.comp (flip (geom L) W))
  exact (congrArg (fun a => express (Z := verticallyDiscrete.obj K) a) h).trans (by
    ext _ _ _
    rfl)

abbrev shapeAt (d : ℕ) := horiz (shape (simplex d))

def along (d : ℕ) (W X : Double.{u}) :
    Hom (prod W (shapeAt d)) X ≃ Hom (prod W (geom (Δ[d] : SSet.{u}))) X where
  toFun f := f.comp (base W (cell d).inv)
  invFun g := g.comp (base W (cell d).hom)
  left_inv f := Hom.ext fun x => congrArg f.app (Prod.ext rfl ((cell d).left x.2))
  right_inv f := Hom.ext fun x => congrArg f.app (Prod.ext rfl ((cell d).right x.2))

def represent (d : ℕ) (W X : Double.{u}) :
    Hom (prod W (shapeAt d)) X ≃ (Δ[d] ⟶ test W X) :=
  (along d W X).trans (adjunct _ W X)

theorem represent_pre (s : Hom (prod W Triangle) X)
    (i : (Δ[1] : SSet.{u}) ⟶ Δ[2]) (j : Hom Line Triangle)
    (h : (cell 2).inv.comp (lift i) = j.comp (cell 1).inv) :
    i ≫ represent 2 W X s = represent 1 W X (s.comp (base W j)) := by
  change i ≫ adjunct _ W X (s.comp (base W (cell 2).inv)) = _
  rw [← adjunct_pre]
  apply congrArg (adjunct (Δ[1] : SSet.{u}) W X)
  exact Hom.ext fun x => congrArg s.app (Prod.ext rfl (Hom.at h x.2))

theorem represent_src (e : Path W X) :
    Weight.collapse ≫ Weight.src ≫ represent 1 W X e =
      represent 1 W X ((src e).comp (fst W Line)) := by
  change Weight.collapse ≫ Weight.src ≫ adjunct _ W X (e.comp (base W (cell 1).inv)) = _
  rw [← adjunct_pre,← adjunct_pre]
  apply congrArg (adjunct (Δ[1] : SSet.{u}) W X)
  exact Hom.ext fun x => congrArg e.app (Prod.ext rfl
    (Hom.at at_start ((lift Weight.collapse).app x.2)))

theorem represent_tgt (e : Path W X) :
    Weight.collapse ≫ Weight.tgt ≫ represent 1 W X e =
      represent 1 W X ((tgt e).comp (fst W Line)) := by
  change Weight.collapse ≫ Weight.tgt ≫ adjunct _ W X (e.comp (base W (cell 1).inv)) = _
  rw [← adjunct_pre,← adjunct_pre]
  apply congrArg (adjunct (Δ[1] : SSet.{u}) W X)
  exact Hom.ext fun x => congrArg e.app (Prod.ext rfl
    (Hom.at at_finish ((lift Weight.collapse).app x.2)))

end Adj

section Glue

variable {W V X : Double.{u}}

theorem left_iff (e : Path W X) (s : Hom (prod W Triangle) X) :
    Weight.first ≫ represent 2 W X s = Weight.fstHorn ≫ represent 1 W X e ↔
    s.comp (base W (hornIn.comp Pasting.bottom)) = e ∧
    s.comp (base W (rimIn.comp long)) = (src e).comp (fst W Line) := by
  rw [Weight.first_iff,← SSet.stdSimplex.yonedaEquiv_δ_comp,
    ← SSet.stdSimplex.yonedaEquiv_δ_comp,← SSet.stdSimplex.yonedaEquiv_δ_comp,
    ← SSet.stdSimplex.yonedaEquiv_σ_comp,SSet.yonedaEquiv.injective.eq_iff,
    SSet.yonedaEquiv.injective.eq_iff]
  rw [represent_pre s _ _ face01,represent_pre s _ _ face02,represent_src,
    (represent 1 W X).injective.eq_iff,(represent 1 W X).injective.eq_iff]

theorem right_iff (e : Path W X) (s : Hom (prod W Triangle) X) :
    Weight.last ≫ represent 2 W X s = Weight.sndHorn ≫ represent 1 W X e ↔
    s.comp (base W (hornIn.comp side)) = e ∧
    s.comp (base W (rimIn.comp long)) = (tgt e).comp (fst W Line) := by
  rw [Weight.last_iff,← SSet.stdSimplex.yonedaEquiv_δ_comp,
    ← SSet.stdSimplex.yonedaEquiv_δ_comp,← SSet.stdSimplex.yonedaEquiv_δ_comp,
    ← SSet.stdSimplex.yonedaEquiv_σ_comp,SSet.yonedaEquiv.injective.eq_iff,
    SSet.yonedaEquiv.injective.eq_iff]
  rw [represent_pre s _ _ face12,represent_pre s _ _ face02,represent_tgt,
    (represent 1 W X).injective.eq_iff,(represent 1 W X).injective.eq_iff]

abbrev restrictShape {d : ℕ} (i : (Δ[d] : SSet.{u}) ⟶ Weight.E)
    (f : Hom W (Pow X)) : Hom (prod W (shapeAt d)) X :=
  (uncurry f).comp (base W ((lift i).comp (cell d).hom))

theorem read_shape {d : ℕ} (i : (Δ[d] : SSet.{u}) ⟶ Weight.E)
    (f : Hom W (Pow X)) :
    represent d W X (restrictShape i f) = i ≫ adjunct Weight.E W X (uncurry f) := by
  rw [← adjunct_pre]
  exact congrArg (adjunct _ W X) ((along d W X).apply_symm_apply
    ((uncurry f).comp (base W (lift i))))

def read (f : Hom W (Pow X)) : Data W X :=
  let a := (left_iff (restrictShape Weight.edge f) (restrictShape Weight.l f)).mp (by
    rw [read_shape,read_shape,← Category.assoc,Weight.squareL,Category.assoc])
  let b := (right_iff (restrictShape Weight.edge f) (restrictShape Weight.r f)).mp (by
    rw [read_shape,read_shape,← Category.assoc,Weight.squareR,Category.assoc])
  ⟨_,_,_,a.1,a.2,b.1,b.2⟩

def build (a : Data W X) : Hom W (Pow X) :=
  curry ((adjunct Weight.E W X).symm
    (Weight.glue (represent 1 W X a.e) (represent 2 W X a.l) (represent 2 W X a.r)
      ((left_iff a.e a.l).mpr ⟨a.l01,a.l02⟩)
      ((right_iff a.e a.r).mpr ⟨a.r12,a.r02⟩)))

theorem read_injective : Function.Injective (read (W := W) (X := X)) := by
  intro f g h
  apply uncurry_inj
  apply (adjunct Weight.E W X).injective
  apply Weight.ext
  · rw [← read_shape,← read_shape]
    apply congrArg (represent 1 W X)
    exact congrArg Data.e h
  · rw [← read_shape,← read_shape]
    apply congrArg (represent 2 W X)
    exact congrArg Data.l h
  · rw [← read_shape,← read_shape]
    apply congrArg (represent 2 W X)
    exact congrArg Data.r h

theorem read_build (a : Data W X) : read (build a) = a := by
  apply Data.ext
  · apply (represent 1 W X).injective
    change represent _ _ _ (restrictShape Weight.edge (build a)) = _
    rw [read_shape,build,uncurry_curry,_root_.Equiv.apply_symm_apply,Weight.glue_edge]
  · apply (represent 2 W X).injective
    change represent _ _ _ (restrictShape Weight.l (build a)) = _
    rw [read_shape,build,uncurry_curry,_root_.Equiv.apply_symm_apply,Weight.glue_left]
  · apply (represent 2 W X).injective
    change represent _ _ _ (restrictShape Weight.r (build a)) = _
    rw [read_shape,build,uncurry_curry,_root_.Equiv.apply_symm_apply,Weight.glue_right]

def equiv (W X : Double.{u}) : Hom W (Pow X) ≃ Data W X where
  toFun := read
  invFun := build
  right_inv := read_build
  left_inv f := read_injective (read_build (read f))

theorem natural (d : Hom W (Pow X)) (g : Hom V W) :
    equiv V X (d.comp g) = (equiv W X d).pull g := rfl

end Glue

section Endpoints

variable {W V X : Double.{u}}

def unit (X : Double.{u}) : Double.Equiv (Double.power Families.one X) X where
  hom := (uncurry (Hom.id _)).comp (pin _ (Hom.id Families.one))
  inv := curry (fst X Families.one)
  left {m n} z := Hom.ext fun x => (z.nat x.1.1 x.1.2 (top m n,())).symm
  right z := X.id z

def atPoint (X : Double.{u}) :
    Double.Equiv (Double.power (geom (Δ[0] : SSet.{u})) X) X :=
  (powerIso point X).trans (unit X)

def edge (X : Double.{u}) : Hom (Pow X) (Double.power Line X) :=
  (powerIso (cell 1) X).hom.comp (Double.restrict (lift Weight.edge) X)

def source (X : Double.{u}) : Hom (Pow X) X :=
  (atPoint X).hom.comp (Double.restrict (lift Weight.source) X)

theorem edge_at (d : Hom W (Pow X)) : uncurry ((edge X).comp d) = (equiv W X d).e := rfl

theorem origin : (lift Weight.src.{u}).comp point.hom = (cell 1).hom.comp start := by
  apply Hom.ext
  intro m n x
  let a := (lift Weight.src.{u}).app (point.hom.app (m := m) (n := n) x)
  have h : (cell 1).inv.app a = start.app (m := m) (n := n) x :=
    Hom.at at_start (point.hom.app x)
  exact ((cell 1).right a).symm.trans (congrArg (cell 1).hom.app h)

theorem source_at (d : Hom W (Pow X)) :
    (source X).comp d = src (equiv W X d).e := by
  apply Hom.ext
  intro m n z
  exact congrArg (d.app z).app
    (Prod.ext rfl (congrArg (lift Weight.edge).app (Hom.at origin (m := m) (n := n) ())))

end Endpoints

section Ambient

open MonoidalCategory
variable {K L : SSet.{u}} {Z : BisimplicialSet.{u}} {X : Double.{u}}

/-- Extension of the small-weight calculation in Reedy.Power to an arbitrary
simplicial set at the level of the parameter, including the pushout E. -/
abbrev disk (K : SSet.{u}) := verticallyDiscrete.obj K

def turn (K : SSet.{u}) (Z : BisimplicialSet.{u}) :
    Hom (dataOf (disk K ⊗ Z)) (prod (dataOf Z) (geom K)) where
  app z := (z.2,z.1)
  nat _ _ _ := rfl

def unturn (K : SSet.{u}) (Z : BisimplicialSet.{u}) :
    Hom (prod (dataOf Z) (geom K)) (dataOf (disk K ⊗ Z)) where
  app z := (z.2,z.1)
  nat _ _ _ := rfl

def evaluate (K : SSet.{u}) (X : Double.{u}) :
    disk K ⊗ obj (Double.power (geom K) X) ⟶ obj X :=
  express ((uncurry (Hom.id (Double.power (geom K) X))).comp (turn K _))

def transpose (f : disk K ⊗ Z ⟶ obj X) : Z ⟶ obj (Double.power (geom K) X) :=
  express (curry ((extract f).comp (unturn K Z)))

theorem evaluation (f : Z ⟶ obj (Double.power (geom K) X)) :
    disk K ◁ f ≫ evaluate K X =
      express ((uncurry (extract f)).comp (turn K Z)) := by
  ext i j z
  rfl

theorem transpose_evaluation (f : Z ⟶ obj (Double.power (geom K) X)) :
    transpose (disk K ◁ f ≫ evaluate K X) = f := by
  rw [evaluation]
  change express (curry (uncurry (extract f))) = f
  rw [curry_uncurry,full]

theorem evaluation_transpose (f : disk K ⊗ Z ⟶ obj X) :
    disk K ◁ transpose f ≫ evaluate K X = f := by
  rw [evaluation]
  change express ((uncurry (curry ((extract f).comp (unturn K Z)))).comp (turn K Z)) = f
  rw [uncurry_curry]
  exact full f

def exponential (K : SSet.{u}) (X : Double.{u}) :
    obj (Double.power (geom K) X) ≅ (ihom (disk K)).obj (obj X) where
  hom := MonoidalClosed.curry (evaluate K X)
  inv := transpose (MonoidalClosed.uncurry (𝟙 _))
  hom_inv_id := by
    have inj : Function.Injective (fun f : obj (Double.power (geom K) X) ⟶
        obj (Double.power (geom K) X) => (disk K ◁ f ≫ evaluate K X)) :=
      Function.LeftInverse.injective (g := transpose) (fun f => transpose_evaluation f)
    apply inj
    dsimp only
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, evaluation_transpose,
      ← MonoidalClosed.uncurry_natural_left, Category.comp_id, MonoidalClosed.uncurry_curry,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  inv_hom_id := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,evaluation_transpose]

theorem restriction (i : K ⟶ L) (X : Double.{u}) :
    map (Double.restrict (lift i) X) ≫ (exponential K X).hom =
      (exponential L X).hom ≫ Ambient.restrict (obj X) i := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre_app,MonoidalClosed.uncurry_natural_left]
  simp only [exponential,MonoidalClosed.uncurry_curry]
  ext i j z
  rfl

def changeIso {A B : Double.{u}} (e : Double.Equiv A B) : obj A ≅ obj B where
  hom := map e.hom
  inv := map e.inv
  hom_inv_id := by
    ext i j z
    exact e.left (m := i.unop.len) (n := j.unop.len) z
  inv_hom_id := by
    ext i j z
    exact e.right (m := i.unop.len) (n := j.unop.len) z

def compare {Y : Double.{u}} (i : K ⟶ L) (e : Double.Equiv (Double.power (geom K) X) Y) :
    CategoryTheory.Arrow.mk (map (e.hom.comp (Double.restrict (lift i) X))) ≅
      CategoryTheory.Arrow.mk (Ambient.restrict (obj X) i) :=
  CategoryTheory.Arrow.isoMk (exponential L X) ((changeIso e).symm ≪≫ exponential K X) (by
    change _ = (map (Double.restrict (lift i) X) ≫ (changeIso e).hom) ≫
      (changeIso e).inv ≫ (exponential K X).hom
    rw [Category.assoc,CategoryTheory.Iso.hom_inv_id_assoc]
    exact (restriction i X).symm)

def sourceIso (X : Double.{u}) :
    CategoryTheory.Arrow.mk (map (source X)) ≅
      CategoryTheory.Arrow.mk (Ambient.restrict (obj X) Weight.source) :=
  compare Weight.source (atPoint X)

def edgeIso (X : Double.{u}) :
    CategoryTheory.Arrow.mk (map (edge X)) ≅
      CategoryTheory.Arrow.mk (Ambient.restrict (obj X) Weight.edge) :=
  compare Weight.edge (powerIso (cell 1) X)

end Ambient

section Evaluation

variable {W X : Double.{u}}

/-- Initial endpoint evaluation on actual lines. -/
def first (X : Double.{u}) : Hom (Double.power Line X) X :=
  src (uncurry (Hom.id _))

theorem first_at (f : Hom W (Double.power Line X)) :
    (first X).comp f = src (uncurry f) := rfl

theorem source_edge (X : Double.{u}) : (first X).comp (edge X) = source X :=
  (source_at (Hom.id (Pow X))).symm

theorem first_square (X : Double.{u}) :
    (first X).comp (powerIso (cell 1) X).hom =
      (atPoint X).hom.comp (Double.restrict (lift Weight.src) X) := by
  apply Hom.ext
  intro m n z
  exact congrArg z.app (Prod.ext rfl (Hom.at origin (m := m) (n := n) ()).symm)

def firstIso (X : Double.{u}) :
    CategoryTheory.Arrow.mk (map (first X)) ≅
      CategoryTheory.Arrow.mk (Ambient.restrict (obj X) Weight.src) := by
  let v := changeIso (powerIso (cell.{u} 1) X)
  refine CategoryTheory.Iso.trans ?_ (compare Weight.src (atPoint X))
  refine CategoryTheory.Arrow.isoMk v.symm (CategoryTheory.Iso.refl _) ?_
  change v.inv ≫ _ = map (first X) ≫ 𝟙 _
  rw [Category.comp_id,← cancel_epi v.hom,CategoryTheory.Iso.hom_inv_id_assoc]
  exact congrArg (fun k => map k) (first_square X).symm

/-- The degeneracy that chooses both inverse edges and both triangles constant. -/
def Data.refl (g : Hom W X) : Data W X where
  e := g.comp (fst W Line)
  l := g.comp (fst W Triangle)
  r := g.comp (fst W Triangle)
  l01 := rfl
  l02 := rfl
  r12 := rfl
  r02 := rfl

def identity (X : Double.{u}) : Hom X (Pow X) := build (Data.refl (.id X))

theorem identity_at (g : Hom W X) :
    equiv W X ((identity X).comp g) = Data.refl g := by
  rw [natural]
  exact congrArg (fun t => Data.pull t g) (read_build (Data.refl (.id X)))

theorem source_identity (X : Double.{u}) :
    (source X).comp (identity X) = Hom.id X := by
  rw [source_at]
  exact congrArg (fun t => src (Data.e t)) (read_build (Data.refl (.id X)))

theorem edge_identity (X : Double.{u}) :
    (edge X).comp (identity X) = curry (fst X Line) := by
  apply uncurry_inj
  rw [edge_at,uncurry_curry]
  exact congrArg Data.e (read_build (Data.refl (.id X)))

theorem source_iff (h : IsSegalSpace (obj X)) :
    IsReedyTrivialFibration (map (source X)) ↔ IsRezkComplete (obj X) :=
  (trivial_iso (sourceIso X)).trans (finite_source h).symm

theorem first_iff (X : Double.{u}) :
    IsReedyTrivialFibration (map (first X)) ↔ Groupoidal.DiscreteTest (obj X) :=
  by
    unfold Groupoidal.DiscreteTest
    have q := trivial_iso (firstIso X)
    change IsReedyTrivialFibration (map (first X)) ↔
      IsReedyTrivialFibration (Ambient.restrict (obj X) Weight.src) at q
    exact q

theorem edge_iff (h : IsCompleteSegalSpaceSpec (obj X)) :
    IsReedyTrivialFibration (map (edge X)) ↔ Groupoidal.DiscreteTest (obj X) := by
  constructor
  · intro p
    apply (first_iff X).mp
    apply Groupoidal.cancel p
    change IsReedyTrivialFibration (map ((first X).comp (edge X)))
    rw [source_edge]
    exact (source_iff h.1).mpr h.2
  · intro hd
    exact (trivial_iso (edgeIso X)).mpr (Groupoidal.edgeAmbient h (Groupoidal.rowKan h.1.1 hd))

end Evaluation

end
end RSTT.Simplicial.Split.Parameter.Pasting.Finite
