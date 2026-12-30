import ModalCodes.Codes

/-!
# Substitution of endpoints in the directed univalence fragment

The sort of each arrow or function is indexed by two expressions for space
codes. Simultaneous substitution acts on both the indices and the terms.
-/
namespace RSTT.Simplicial.DirectedUniverse.Modal.OpenCodes
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension RSTT.Simplicial.DirectedUniverse.Modal.Opposite
universe u v w
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

namespace Edge

open DU Inverse

variable {I J K : Type v}
variable {P : Scope.{v,w} I} {Q : Scope.{v,w} J} {R : Scope.{v,w} K}
variable {a b : I} {k : Kind}

structure Over (P : Scope I) (Q : Scope J) (f : I → J) where
  term : ∀ {a b k}, P a b k → Expr Q (f a) (f b) k

def map {f : I → J} (σ : Over P Q f) {k} : Expr P a b k → Expr Q (f a) (f b) k
  | .var i => σ.term i
  | .act e => .act (map σ e)
  | .glue g => .glue (map σ g)

theorem identity (t : Expr P a b k) :
    map (P := P) (Q := P) (f := id) ⟨Expr.var⟩ t = t := by
  induction t with
  | var => rfl
  | act _ h => exact congrArg Expr.act h
  | glue _ h => exact congrArg Expr.glue h

theorem compose {f : I → J} {g : J → K}
    (σ : Over P Q f) (τ : Over Q R g) (t : Expr P a b k) :
    map τ (map σ t) = map (f := g ∘ f) (Q := R) ⟨fun i => map τ (σ.term i)⟩ t := by
  induction t with
  | var => rfl
  | act _ h => exact congrArg Expr.act h
  | glue _ h => exact congrArg Expr.glue h

def changePath {f : I → J} (σ : Over P Q f) {x y : Expr P a b k} :
    Path x y → Path (map σ x) (map σ y)
  | .beta g => .beta (map σ g)
  | .eta e => .eta (map σ e)

abbrev Vars (V : Names.{v}) := Scope.{v,w} (Code V true)

variable {V W : Names.{v}} {X Y : Double.{u+1}}

structure Assignment (P : Vars.{v,w} V) (X : Double.{u+1}) where
  codes : OpenCodes.Env V X
  terms : DU.Env P X
  agrees : ∀ a, terms.code a = OpenCodes.eval codes a

structure Subst (P : Vars.{v,w} V) (Q : Vars.{v,w} W) where
  codes : Sub V W
  terms : Over P Q (Code.subst codes)

section
variable {P : Vars.{v,w} V} {Q : Vars.{v,w} W} (ρ : Assignment Q X) (σ : Subst P Q)
variable {a b : Code V true}

def replace : Assignment P X where
  codes := OpenCodes.replace ρ.codes σ.codes
  terms := {
    code := fun a => ρ.terms.code (a.subst σ.codes)
    val := fun i => DU.eval ρ.terms (σ.terms.term i)
    fixed := fun i => DU.endpoints ρ.terms (σ.terms.term i) }
  agrees a := (ρ.agrees _).trans (OpenCodes.eval_subst ρ.codes σ.codes a)

theorem evaluation (t : Expr P a b k) :
    DU.eval ρ.terms (map σ.terms t) = DU.eval (replace ρ σ).terms t := by
  induction t with
  | var => rfl
  | act _ h => exact congrArg Action.comparison.comp h
  | glue _ h => exact congrArg inverse.comp h

theorem fixed (t : Expr P a b k) :
    (ends k).comp (DU.eval ρ.terms (map σ.terms t)) =
    pair (OpenCodes.eval (replace ρ σ).codes a) (OpenCodes.eval (replace ρ σ).codes b) := by
  rw [evaluation, DU.endpoints, (replace ρ σ).agrees a, (replace ρ σ).agrees b]

theorem roundTrip {x y : Expr P a b k} (h : Path x y) :
    (DU.path ρ.terms (changePath σ.terms h)).run =
      (DU.path (replace ρ σ).terms h).run := by
  cases h with
  | beta f =>
    exact congrArg (deformAt (Classical.choice Directed.right).toDeformation)
      (evaluation ρ σ f)
  | eta e =>
    exact congrArg (deformAt (Classical.choice Directed.left).toDeformation)
      (evaluation ρ σ e)

def pull (g : Hom Y X) : Assignment Q Y where
  codes := OpenCodes.pull ρ.codes g
  terms := ρ.terms.pull g
  agrees a := (congrArg (fun c => Hom.comp c g) (ρ.agrees a)).trans
    (OpenCodes.eval_pull ρ.codes g a).symm

theorem roundTrip_pull (g : Hom Y X) {x y : Expr P a b k} (h : Path x y) :
    (DU.path (replace (pull ρ g) σ).terms h).run =
      (DU.path (replace ρ σ).terms h).run.comp (over g Vertical.interval) := by
  rw [← roundTrip, ← roundTrip ρ]
  exact DU.path_pull ρ.terms g (changePath σ.terms h)

end
end Edge

end
end RSTT.Simplicial.DirectedUniverse.Modal.OpenCodes
