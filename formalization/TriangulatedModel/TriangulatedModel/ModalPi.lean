import TriangulatedModel.Box
import TriangulatedModel.RowProducts

/-!
# Functions of an annotated variable

The right adjoint takes the motive's entire display as input. Thus
the local universe for the function type is the object of motives.
Abstraction transposes a term, and application restricts its inverse
transpose along the graph of the locked argument.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived Simplicial
open RSTT.LICS RSTT.LICS.Mode
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

open ModeAction RowProducts
namespace Locked
variable {Γ Δ : Cubes.{u}} (μ : Mode) (A : Family ((lock μ).obj Γ))
    (C : Family (total μ A))

abbrev argument (D : Display.{u}) := Over.mk ((read μ).map D.p)

def functions (D M : Display.{u}) : Display.{u} :=
  ⟨_,_,((space (argument μ D)).map M.p).left,
    RowProducts.fibration _ ((stable μ).rows _ (fun j => Rows.component _ D.fib j)) _⟩

abbrev param := Over.mk (name μ A)

def encode : param μ A ⟶ (space (argument μ A.d)).obj C.d.V :=
  (adjoint (argument μ A.d)).homEquiv _ _ C.name

def pi : Family Γ := ⟨functions μ A.d C.d,(encode μ A C).left⟩

def lam (t : C.Value) : (pi μ A C).Value :=
  ⟨((adjoint (argument μ A.d)).homEquiv (param μ A) C.d.E t.val).left,by
    have e := (adjoint (argument μ A.d)).homEquiv_naturality_right
      (X := param μ A) t.val C.d.p
    rw [t.2] at e
    exact congrArg (fun t => Over.Hom.left t) e.symm⟩

def sectionOf (f : (pi μ A C).Value) :
    param μ A ⟶ (space (argument μ A.d)).obj C.d.E :=
  Over.homMk f.val (by
    have h := Over.w ((space (argument μ A.d)).map C.d.p)
    rw [← h,← Category.assoc]
    exact (congrArg (· ≫ _) f.2).trans (Over.w (encode μ A C)))

theorem sectionOf_over (f : (pi μ A C).Value) :
    sectionOf μ A C f ≫ (space (argument μ A.d)).map C.d.p = encode μ A C :=
  Over.OverMorphism.ext f.2

def body (f : (pi μ A C).Value) : C.Value :=
  ⟨((adjoint (argument μ A.d)).homEquiv _ _).symm (sectionOf μ A C f),by
    rw [← Adjunction.homEquiv_naturality_right_symm,sectionOf_over,encode,
      Equiv.symm_apply_apply]⟩

theorem beta (t : C.Value) : body μ A C (lam μ A C t) = t := by
  have h : sectionOf μ A C (lam μ A C t) =
      (adjoint (argument μ A.d)).homEquiv (param μ A) C.d.E t.val :=
    Over.OverMorphism.ext rfl
  apply Subtype.ext
  dsimp only [body]
  rw [h,Equiv.symm_apply_apply]

theorem pi_eta (f : (pi μ A C).Value) : lam μ A C (body μ A C f) = f := by
  apply Subtype.ext
  exact congrArg (fun t => Over.Hom.left t)
    (((adjoint (argument μ A.d)).homEquiv _ _).apply_symm_apply (sectionOf μ A C f))

def app (f : (pi μ A C).Value) (a : A.Value) : (C.pull (graph μ A a)).Value :=
  substitute (body μ A C f) (graph μ A a)

theorem app_beta (t : C.Value) (a : A.Value) :
    app μ A C (lam μ A C t) a = substitute t (graph μ A a) := by
  rw [app,beta]

def bind (f : Δ ⟶ Γ) : param μ (subst μ A f) ⟶ param μ A :=
  Over.homMk f (name_subst μ A f).symm

theorem tensor_bind (f : Δ ⟶ Γ) :
    (tensor (argument μ A.d)).map (bind μ A f) = lift μ A f := rfl

theorem encode_subst (f : Δ ⟶ Γ) :
    encode μ (subst μ A f) (C.pull (lift μ A f)) = bind μ A f ≫ encode μ A C := by
  rw [encode,encode,← Adjunction.homEquiv_naturality_left,tensor_bind]
  rfl

theorem pi_subst (f : Δ ⟶ Γ) :
    pi μ (subst μ A f) (C.pull (lift μ A f)) = (pi μ A C).pull f :=
  congrArg (Family.mk (functions μ A.d C.d))
    (congrArg (fun t => Over.Hom.left t) (encode_subst μ A C f))

def rebase (f : (pi μ A C).Value) (g : Δ ⟶ Γ) :
    (pi μ (subst μ A g) (C.pull (lift μ A g))).Value :=
  ⟨g ≫ f.val,by
    change (_ ≫ _) ≫ (pi μ A C).d.p =
      (encode μ (subst μ A g) (C.pull (lift μ A g))).left
    rw [Category.assoc,f.2,encode_subst]
    rfl⟩

theorem lam_subst (t : C.Value) (g : Δ ⟶ Γ) :
    lam μ (subst μ A g) (C.pull (lift μ A g)) (substitute t (lift μ A g)) =
      rebase μ A C (lam μ A C t) g :=
  Subtype.ext (congrArg (fun t => Over.Hom.left t)
    ((adjoint (argument μ A.d)).homEquiv_naturality_left (bind μ A g) t.val))

theorem body_subst (f : (pi μ A C).Value) (g : Δ ⟶ Γ) :
    body μ (subst μ A g) (C.pull (lift μ A g)) (rebase μ A C f g) =
      substitute (body μ A C f) (lift μ A g) := by
  have e := lam_subst μ A C (body μ A C f) g
  rw [pi_eta] at e
  rw [← e,beta]

theorem app_subst (f : (pi μ A C).Value) (a : A.Value) (g : Δ ⟶ Γ) :
    (app μ (subst μ A g) (C.pull (lift μ A g))
      (rebase μ A C f g) (substitute a ((lock μ).map g))).val = g ≫ (app μ A C f a).val := by
  rw [app,body_subst]
  change graph μ (subst μ A g) _ ≫ lift μ A g ≫ (body μ A C f).val =
    g ≫ graph μ A a ≫ (body μ A C f).val
  rw [← Category.assoc,graph_lift,Category.assoc]

end Locked
end RSTT.Triangulated.Context
