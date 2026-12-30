import CubicalReflection.Site
import TinyInterval.Reflection

/-! Split the chain retracts of the original Dedekind cubes at every
vertical degree. The strict reflection unit induces an isomorphism on
the chain restriction before any fibrant replacement. -/

open CategoryTheory Opposite
open scoped Simplicial
namespace TinyInterval.Derived.Bridge
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

def bit : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

def coordinates : (n : ℕ) → Vertex n ≃ (Shape.cube n).points
  | 0 => {toFun := fun _ => (0 : Fin 1), invFun := fun _ => (), left_inv := fun _ => rfl,
          right_inv := fun _ => Subsingleton.elim (α := Fin 1) _ _}
  | n+1 => Equiv.prodCongr (coordinates n) bit

theorem below (n : ℕ) (x y : Vertex n) :
    Below x y ↔ coordinates n x ≤ coordinates n y := by
  induction n with
  | zero => exact iff_of_true trivial le_rfl
  | succ n ih =>
    change Below x.1 y.1 ∧ (x.2 = true → y.2 = true) ↔
      coordinates n x.1 ≤ coordinates n y.1 ∧ bit x.2 ≤ bit y.2
    rw [ih]
    exact and_congr_right fun _ => by cases x.2 <;> cases y.2 <;> decide

namespace Chart
variable (P : Shape)

def dim := (P.retract).choose
def inclusion := (P.retract).choose_spec.choose
def projection := (P.retract).choose_spec.choose_spec.choose

def read : Vertex (dim P) → P.points :=
  (show (Shape.cube (dim P)).points →o P.points from projection P) ∘ coordinates _

def write : P.points → Vertex (dim P) :=
  (coordinates _).symm ∘ (show P.points →o (Shape.cube (dim P)).points from inclusion P)

theorem retraction (x : P.points) : read P (write P x) = x := by
  unfold read write
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact congrArg (fun f : P.points →o P.points => f x)
    (P.retract.choose_spec.choose_spec.choose_spec)

theorem read_mono {x y : Vertex (dim P)} (h : Below x y) : read P x ≤ read P y :=
  (show (Shape.cube (dim P)).points →o P.points from projection P).monotone ((below _ _ _).mp h)

theorem write_mono {x y : P.points} (h : x ≤ y) : Below (write P x) (write P y) := by
  rw [below]
  unfold write
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact (show P.points →o (Shape.cube (dim P)).points from inclusion P).monotone h

end Chart

def cell (P : Shape) (d : SimplexCategory) : Cell := ⟨Chart.dim P,d.len⟩

variable {P Q R : Shape} {d e k : SimplexCategory}

def sub (f : P ⟶ Q) (i : d ⟶ e) : Cell.Hom (cell P d) (cell Q e) where
  cube x := Chart.write Q ((show P.points →o Q.points from f) (Chart.read P x))
  simplex := i.toOrderHom
  cube_mono h := Chart.write_mono Q
    ((show P.points →o Q.points from f).monotone (Chart.read_mono P h))
  simplex_mono h := i.toOrderHom.monotone h

theorem sub_comp (f : P ⟶ Q) (g : Q ⟶ R) (i : d ⟶ e) (j : e ⟶ k) :
    Cell.thenMap (sub f i) (sub g j) = sub (f ≫ g) (i ≫ j) := by
  apply Cell.Hom.ext
  · intro x
    unfold Cell.thenMap sub
    simp only [Function.comp_apply, Chart.retraction]
    rfl
  · intro x
    rfl

abbrev idem (P : Shape) (d : SimplexCategory) := sub (𝟙 P) (𝟙 d)

abbrev Fixed (X : Space.{u}) (P : Shape) (d : SimplexCategory) :=
  {x : X.obj (cell P d) // X.res (idem P d) x = x}

def pull (X : Space.{u}) (f : P ⟶ Q) (i : d ⟶ e) (x : Fixed X Q e) : Fixed X P d :=
  ⟨X.res (sub f i) x.val, by rw [X.res_comp, idem, sub_comp,Category.id_comp,Category.id_comp]⟩

theorem pull_comp (X : Space.{u}) (f : P ⟶ Q) (g : Q ⟶ R) (i : d ⟶ e) (j : e ⟶ k)
    (x : Fixed X R k) : pull X f i (pull X g j x) = pull X (f ≫ g) (i ≫ j) x :=
  Subtype.ext ((X.res_comp _ _ _).trans (by rw [sub_comp]; rfl))

def split (X : Space.{u}) : Cubes.{u} where
  obj P := {
    obj d := Fixed X P.unop d.unop
    map i := ↾pull X (𝟙 _) i.unop
    map_id _ := by apply ConcreteCategory.hom_ext; intro x; exact Subtype.ext x.property
    map_comp i j := by
      apply ConcreteCategory.hom_ext
      intro x
      exact (pull_comp X (𝟙 _) (𝟙 _) j.unop i.unop x).symm }
  map f := {
    app _ := ↾pull X f.unop (𝟙 _)
    naturality d e i := by
      apply ConcreteCategory.hom_ext
      intro x
      exact (pull_comp X f.unop (𝟙 _) (𝟙 _) i.unop x).trans
        ((pull_comp X (𝟙 _) f.unop i.unop (𝟙 _) x).symm) }
  map_id _ := by apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x; exact Subtype.ext x.property
  map_comp f g := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    exact (pull_comp X g.unop f.unop (𝟙 _) (𝟙 _) x).symm

def splitMap {X Y : Space.{u}} (a : Map X Y) : split X ⟶ split Y where
  app P := {
    app d := ↾fun x => ⟨a.app _ x.val,
      (a.natural _ _).symm.trans (congrArg (a.app _) x.property)⟩
    naturality _ _ _ := by
      apply ConcreteCategory.hom_ext
      intro x
      exact Subtype.ext (a.natural _ _) }
  naturality _ _ _ := by apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x; exact Subtype.ext (a.natural _ _)

open Reflection

theorem probe (n d : SimplexCategory) : Probe (idem (.chain n) d) := by
  let e := idem (.chain n) d
  refine ⟨cell (.chain n) d, Cell.ident _, e, Cell.ident _, ⟨?_,?_⟩, rfl⟩
  · exact (sub_comp _ _ _ _).trans (by rw [Category.id_comp,Category.id_comp])
  · intro x y
    rcases le_total (α := Fin (n.len + 1)) (Chart.read (.chain n) x)
        (Chart.read (.chain n) y) with h | h
    · exact .inl (Chart.write_mono _ h)
    · exact .inr (Chart.write_mono _ h)

theorem isIso_plus (X : Space.{u}) : IsIso (restrict.map (splitMap (unitPlus X))) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro n
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro d
  let P := cell (.chain n.unop) d.unop
  let e := idem (.chain n.unop) d.unop
  let a : (sieve P).obj P := ⟨e,probe _ _⟩
  let back (t : Fixed (plus X) (.chain n.unop) d.unop) : Fixed X (.chain n.unop) d.unop :=
    ⟨t.val.app P a, (t.val.natural e a).symm.trans (congrArg (t.val.app P) (Subtype.ext
      (show Cell.thenMap e e = e from (sub_comp _ _ _ _).trans
        (by rw [Category.id_comp,Category.id_comp]))))⟩
  refine ⟨↾back,?_,?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext x.property
  · apply ConcreteCategory.hom_ext
    intro t
    exact Subtype.ext ((along t.val e a.property).trans t.property)

theorem isIso_eta (X : Space.{u}) : IsIso (restrict.map (splitMap (eta X))) := by
  have := isIso_plus X
  have := isIso_plus (plus X)
  exact inferInstanceAs (IsIso ((restrict.map (splitMap (unitPlus X))) ≫
    (restrict.map (splitMap (unitPlus (plus X))))))

end
end TinyInterval.Derived.Bridge
