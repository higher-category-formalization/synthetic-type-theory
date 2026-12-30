import ModalSpaces.Relative

/-!
# The one-arrow syntax of directed univalence

Two variables with specified space-code labels have different sorts.
One is an arrow in the universe. The other is an ordinary function on
the decoded families. Each conversion is a term former. Round trips
are path constructors whose endpoints stay fixed under substitution.
-/
namespace RSTT.Simplicial.DirectedUniverse.Modal.DU
open Transfer Transfer.Double Families UniverseExtension Inverse
universe u v w
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

inductive Kind
  | edge
  | fn

abbrev Scope (I : Type v) := I → I → Kind → Type w

variable {I : Type v} {P Q R : Scope.{v,w} I} {a b : I} {k : Kind}

inductive Expr (P : Scope I) (a b : I) : Kind → Type _ where
  | var {k : Kind} : P a b k → Expr P a b k
  | act : Expr P a b .edge → Expr P a b .fn
  | glue : Expr P a b .fn → Expr P a b .edge

abbrev Subst (P Q : Scope I) := ∀ {a b k}, P a b k → Expr Q a b k

def Expr.subst (σ : Subst P Q) {k : Kind} : Expr P a b k → Expr Q a b k
  | .var i => σ i
  | .act e => .act (e.subst σ)
  | .glue f => .glue (f.subst σ)

theorem Expr.identity (t : Expr P a b k) : t.subst (Q := P) Expr.var = t := by
  induction t with
  | var => rfl
  | act _ h => exact congrArg Expr.act h
  | glue _ h => exact congrArg Expr.glue h

theorem Expr.compose (σ : Subst P Q) (τ : Subst Q R) (t : Expr P a b k) :
    (t.subst σ).subst τ = t.subst (fun i => (σ i).subst τ) := by
  induction t with
  | var => rfl
  | act _ h => exact congrArg Expr.act h
  | glue _ h => exact congrArg Expr.glue h

/-- These are generators of propositional equality. No judgmental
equation on the syntax or strict equality on its interpretation is used. -/
inductive Path : {k : Kind} → Expr P a b k → Expr P a b k → Type _ where
  | beta (f : Expr P a b .fn) : Path (.act (.glue f)) f
  | eta (e : Expr P a b .edge) : Path (.glue (.act e)) e

def Path.subst (σ : Subst P Q) {x y : Expr P a b k} :
    Path x y → Path (x.subst σ) (y.subst σ)
  | .beta f => .beta (f.subst σ)
  | .eta e => .eta (e.subst σ)

def obj : Kind → Double.{u+1}
  | .edge => Action.arrows.{u}
  | .fn => Action.functions.{u}

def ends : (k : Kind) → Hom (obj.{u} k) (prod Spaces.{u} Spaces)
  | .edge => Action.endpoints
  | .fn => Triangle.Based.endpoints

structure Env (P : Scope I) (X : Double.{u+1}) where
  code : I → Hom X Spaces.{u}
  val : ∀ {a b k}, P a b k → Hom X (obj.{u} k)
  fixed : ∀ {a b k} (i : P a b k), (ends k).comp (val i) = pair (code a) (code b)

variable {X W : Double.{u+1}} (ρ : Env P X)

def Env.pull (g : Hom W X) : Env P W where
  code i := (ρ.code i).comp g
  val j := (ρ.val j).comp g
  fixed j := congrArg (fun z => Hom.comp z g) (ρ.fixed j)

def eval (ρ : Env P X) {k : Kind} : Expr P a b k → Hom X (obj.{u} k)
  | .var i => ρ.val i
  | .act e => Action.comparison.comp (eval ρ e)
  | .glue f => inverse.comp (eval ρ f)

theorem endpoints (t : Expr P a b k) :
    (ends k).comp (eval ρ t) = pair (ρ.code a) (ρ.code b) := by
  induction t with
  | var i => exact ρ.fixed i
  | act _ h => exact h
  | glue f h => exact (congrArg (fun z => Hom.comp z (eval ρ f)) inverse_over).trans h

def Env.replace (σ : Subst Q P) : Env Q X where
  code := ρ.code
  val i := eval ρ (σ i)
  fixed i := endpoints ρ (σ i)

theorem eval_subst (σ : Subst Q P) (t : Expr Q a b k) :
    eval ρ (t.subst σ) = eval (ρ.replace σ) t := by
  induction t with
  | var => rfl
  | act _ h => exact congrArg Action.comparison.comp h
  | glue _ h => exact congrArg inverse.comp h

private theorem post {Y Z : Double.{u+1}} {r : Hom W Y} {s : Hom X Y}
    (f : Hom Y Z) (g : Hom W X) (h : r = s.comp g) : f.comp r = (f.comp s).comp g :=
  congrArg f.comp h

theorem eval_pull (g : Hom W X) (t : Expr P a b k) :
    eval (ρ.pull g) t = (eval ρ t).comp g := by
  induction t with
  | var => rfl
  | act _ h => exact post Action.comparison g h
  | glue _ h => exact post inverse g h

/-- Functions are evaluated on the actual pullbacks of the families.
The formula uses the chosen action of the generic left fibration. -/
theorem eval_function (f : Expr P a b .fn) :
    (proj (tgt.comp (eval ρ f))).comp (read (eval ρ f)) = proj (src.comp (eval ρ f)) :=
  read_over _

theorem eval_transport (e : Expr P a b .edge) :
    (elt (Action.finish.comp (eval ρ e))).comp (read (eval ρ (.act e))) =
    raw.comp (Action.value.map.comp (input (eval ρ e))) :=
  computes _

def path {x y : Expr P a b k} (h : Path x y) :
    Relative.Over (ends k) (eval ρ x) (eval ρ y) :=
  match h with
  | .beta f => (Classical.choice Directed.right).pull (eval ρ f)
  | .eta e => (Classical.choice Directed.left).pull (eval ρ e)

theorem path_subst (σ : Subst Q P) {x y : Expr Q a b k} (h : Path x y) :
    (path ρ (h.subst σ)).run = (path (ρ.replace σ) h).run := by
  cases h with
  | beta f =>
    exact congrArg (deformAt (Classical.choice Directed.right).toDeformation) (eval_subst ρ σ f)
  | eta e =>
    exact congrArg (deformAt (Classical.choice Directed.left).toDeformation) (eval_subst ρ σ e)

theorem path_pull (g : Hom W X) {x y : Expr P a b k} (h : Path x y) :
    (path (ρ.pull g) h).run = (path ρ h).run.comp (over g Vertical.interval) := by
  cases h with
  | beta f =>
    exact congrArg (deformAt (Classical.choice Directed.right).toDeformation) (eval_pull ρ g f)
  | eta e =>
    exact congrArg (deformAt (Classical.choice Directed.left).toDeformation) (eval_pull ρ g e)

end
end RSTT.Simplicial.DirectedUniverse.Modal.DU
