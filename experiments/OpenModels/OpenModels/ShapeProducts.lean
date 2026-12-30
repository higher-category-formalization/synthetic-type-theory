import OpenModels.Transfer
import OpenCopy.Simplicial.Segal.Explicit

/-!
# Shape-indexed RS 5.6 in the open model

Families need only admit a comparison at each point of K.
Realizing the input section and the extensionality instance is
independent of the bounds on ordinary function observations.
-/
namespace RSTT.OpenSemantics.Graph.ShapeProducts
open OpenOrdinary Interpretation Simplicial Simplicial.OpenSegal
open Relative (push)
open Transfer
universe u v w
variable {M : Interpretation.{u} sig} {G : Ground.{v}}
  {n m : Nat} {B : Base theory n} {Γ : Ctx sig n m}
  {ρ : M.Env n} {γ : Store M G m}
  {I : Cube sig} {K : Shape I} {Y : Ty sig (n+1) m}
  (ok : M.Models theory) (ctx : Valid B Γ ρ γ γ) (w : WFContext B Γ)
  (y : IsType (B.over K) (Γ.ps .weaken) Y)

noncomputable section
open Classical

include ok ctx w y in
theorem premise :
    rel ρ γ (shapeAssumption K Y) (lam fun _ => centers) (lam fun _ => centers) := by
  intro x r e
  rw [const_beta, const_beta]
  let h := formed ok ctx (Diagram.form horn₂₁ (emptyData w y).form)
  exact instance46 (formed ok (ctx.extend h (h.per.ll e)) (shapePremiseData w y).form)

variable {Z : (x : Val M.Carrier) → M.Contains K x → Type w}

/-- Total observation map. The fallback at nonmembers is never used
as an element of any of the fibers. -/
def sectionOf (f : (x : Val M.Carrier) → M.Contains K x → Obs M G) : Obs M G :=
  sectionVal fun x => if hx : M.Contains K x then f x hx else ground G.star

theorem sectionOf_at (f : (x : Val M.Carrier) → M.Contains K x → Obs M G)
    (x : Val M.Carrier) (hx : M.Contains K x) : atPt (sectionOf f) x = f x hx := by
  change (if h : M.Contains K x then f x h else ground G.star) = _
  exact dite_eq_left hx

def dependent (f : (x : Val M.Carrier) → (hx : M.Contains K x) →
      Segal.Evidence ok (ctx.over hx) y) :
    Segal.Evidence ok ctx (emptyData w y).form := by
  let d := sectionOf (K := K) fun x hx => (rep (f x hx)).val
  have e : rel ρ γ (Ty.shapePi K (isSegal Y)) d d := by
    refine ⟨?_,fun _ h => False.elim h.2⟩
    intro x h
    rw [show atPt d x = _ from sectionOf_at _ x h]
    exact (rep (f x h)).property
  let r := rel_arrow.mp (sound ok (rule56Shape w y).typed ctx).2 _ _ e
  exact (formed ok ctx (segalForm (emptyData w y).form)).per.element
    (rel_arrow.mp r _ _ (premise ok ctx w y))

def compareShape (h : Good ρ γ γ (.shapePi K Y))
    (q : ∀ x hx, Comparison (h.2.1 x hx).per (Z x hx)) :
    Comparison h.per ((x : Val M.Carrier) → (hx : M.Contains K x) → Z x hx) where
  realize f := sectionOf (K := K) fun x hx => (q x hx).realize (f x hx)
  valid f := by
    refine ⟨?_,fun _ b => False.elim b.2⟩
    intro x hx
    rw [sectionOf_at _ x hx]
    exact (q x hx).valid _
  faithful f g e := by
    funext x hx
    apply (q x hx).faithful
    have r := e.1 x hx
    rw [sectionOf_at _ x hx, sectionOf_at _ x hx] at r
    exact r
  covers a e := by
    let l := fun x hx => (q x hx).covers _ (e.1 x hx)
    refine ⟨fun x hx => choose (l x hx), ?_,fun _ b => False.elim b.2⟩
    intro x hx
    rw [sectionOf_at _ x hx]
    exact choose_spec (l x hx)

variable (q : ∀ x hx, Comparison (formed ok (ctx.over hx) y).per (Z x hx))
  (f : ∀ x hx, Inverse (hornRestriction ok (Z x hx)))

def restrictionProduct :
    Inverse (hornRestriction ok ((x : Val M.Carrier) → (hx : M.Contains K x) → Z x hx)) :=
  toNative ok ctx (emptyData w y).form (compareShape (formed ok ctx (emptyData w y).form) q)
    (dependent ok ctx w y fun x hx => fromNative ok (ctx.over hx) y (q x hx) (f x hx))

theorem restrictionProduct_at
    (d : Diagrams M horn₂₁ ((x : Val M.Carrier) → (hx : M.Contains K x) → Z x hx))
    (x : Val M.Carrier) (hx : M.Contains K x) :
    (fun t h => (restrictionProduct ok ctx w y q f).inv d t h x hx) =
      (f x hx).inv (fun t h => d t h x hx) := by
  let k := restrictionProduct ok ctx w y q f
  let a : Diagrams M triangle (Z x hx) := fun t h => k.inv d t h x hx
  have e : hornRestriction ok (Z x hx) a = fun t h => d t h x hx :=
    congrArg (fun u t h => u t h x hx) (k.right d)
  exact ((f x hx).left a).symm.trans (congrArg (f x hx).inv e)

end
end RSTT.OpenSemantics.Graph.ShapeProducts
