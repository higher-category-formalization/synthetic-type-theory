import TriangulatedModel.DependentEquality
import FlatParameters.Rules

/-!
# Reading the shared flat-parameter frame

The ordinary syntax stores the raw TT types and a LICS frame in one
environment. A scope on any equivalent frame reads entries using the
same semantic elements. Conversion of raw types preserves accessibility.
Keys act on the semantic values at the actual lock suffix.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
open RSTT.LICS RSTT.LICS.Mode
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

open ModeAction
open FlatParameters (Env Judges)
namespace Scope
variable {g : Env} {X Y : Cubes.{u}} {Γ : Ctx g.types.length} {i : Nat}
    {μ ν : Mode} {a b : TT.Expr}

abbrev Frame (g : Env) (X : Cubes.{u}) := Scope g.frame X

def frame (G : Scope Γ X) (h : g.SameUse Γ) : Frame g X where
  lookup j ρ u := G.lookup j ρ ((h j ρ).mp u)
  post j ρ _ k u := G.post j k ((h j ρ).mp u)

theorem frame_sub (G : Scope Γ X) (h : g.SameUse Γ) (f : Y ⟶ X) :
    (G.sub f).frame h = (G.frame h).sub f := rfl

theorem frame_lock (G : Scope Γ X) (h : g.SameUse Γ) (μ : Mode) :
    (G.locked μ).frame (g := g.lock μ) (h.lock μ) = (G.frame h).locked μ := rfl

theorem frame_snoc (G : Scope Γ X) (h : g.SameUse Γ) (μ : Mode) (A : Family ((lock μ).obj X))
    (t : Expr g.types.length) (a : TT.Expr) :
    (G.snoc μ t A).frame (h.snoc μ t a) = (G.frame h).snoc μ .one A := by
  unfold frame snoc
  congr 1
  funext i ρ k
  cases i using Fin.cases <;> rfl

namespace Frame
variable (G : Frame g X)

def atUse (u : g.use i ρ) : Element ((lock ρ).obj X) :=
  G.lookup ⟨i,u.choose⟩ ρ u.choose_spec

def atEntry (e : g.Entry i ρ a) : Element ((lock ρ).obj X) := atUse G e.2

theorem entry_var (e : g.Entry i .plain a) :
    Judges g (.var i) a ∧ Elab (.tm G (.var ⟨i,e.2.choose⟩)
      (g.frame.type ⟨i,e.2.choose⟩) (atEntry G e).type ⟨(atEntry G e).point,rfl⟩) :=
  ⟨.var e,.var _ _⟩

def available (d : Judges g (.var i) a) : Element X := atUse G (d.access rfl)

def crisp (d : Judges g (.one .repr (.var i)) a) : Element ((lock .flat).obj X) :=
  atUse G (d.restricted rfl)

theorem atEntry_sub (e : g.Entry i ρ a) (f : Y ⟶ X) :
    atEntry (g := g) (G.sub f) e = (atEntry G e).pull ((lock ρ).map f) := rfl

theorem atEntry_lock (e : (g.lock μ).Entry i ν a) :
    atEntry (G.locked μ) e =
      (atEntry G (Env.entry_lock.mp e)).pull ((compLock μ ν).hom.app X) := rfl

theorem atEntry_key (e : g.Entry i μ a) (k : Cell μ ν) (e' : g.Entry i ν a) :
    (atEntry G e).pull ((key k).app X) = atEntry G e' :=
  G.post _ k e.2.choose_spec

theorem atEntry_zero (A : Family ((lock μ).obj X)) (e : (g.snoc μ a).Entry 0 ν b) :
    atEntry (G.snoc μ .one A) e = last μ A ν (Env.entry_zero.mp e).2 := rfl

theorem atEntry_succ (A : Family ((lock μ).obj X)) (e : (g.snoc μ a).Entry (i+1) ν b) :
    ∃ c, ∃ h : g.Entry i ν c, c.wk 0 = b ∧
      atEntry (G.snoc μ .one A) e =
        (atEntry G h).pull ((lock ν).map (Locked.projection μ A)) := by
  obtain ⟨c,h,w⟩ := Env.entry_succ.mp e
  exact ⟨c,h,w,rfl⟩

theorem entry_pair (A : Family ((lock μ).obj X)) (e : (g.snoc μ a).Entry 0 ν b)
    (f : Y ⟶ X) (t : (Locked.subst μ A f).Value) :
    (atEntry (G.snoc μ .one A) e).pull ((lock ν).map (Locked.pair μ A f t)) =
      ⟨A.d,(key (Env.entry_zero.mp e).2).app Y ≫ t.val⟩ :=
  congrArg (Element.mk A.d) (Locked.access_pair μ A _ f t)

end Frame
end Scope
end RSTT.Triangulated.Context
