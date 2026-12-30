import ModalCodes.Codes

/-!
# A code for a product with one dependent symbol

The body has a fresh space variable over the extension by the locked domain.
It may be replaced by an expression in the new extended context. The same
syntax handles use of the symbol in the codomain of nested function spaces.
-/
namespace RSTT.Simplicial.DirectedUniverse.Modal.OpenCodes
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension RSTT.Simplicial.DirectedUniverse.Modal.Opposite
universe u v w
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

def More (V : Names.{v}) : Names.{v}
  | true => Option (V true)
  | false => V false

variable {V W U : Names.{v}} {p : Bool}

def weaken : Sub V (More V)
  | true, i => .var (some i)
  | false, i => .var i

def fresh : Code (More V) true := .var none

def extend (σ : Sub V W) (t : Code (More W) true) : Sub (More V) (More W)
  | true, none => t
  | true, some i => (σ i).subst weaken
  | false, i => (σ i).subst weaken

theorem extend_weaken (σ : Sub V W) (t : Code (More W) true) (a : Code V p) :
    (a.subst weaken).subst (extend σ t) = (a.subst σ).subst weaken := by
  rw [Code.compose, Code.compose]
  have h : (fun {q} (i : V q) => (weaken i).subst (extend σ t)) =
      (fun {q} (i : V q) => (σ i).subst weaken) := by
    funext q i
    cases q <;> rfl
  rw [h]

structure Product (V : Names.{v}) where
  domain : Code V false
  body : Code (More V) true

def Product.subst (σ : Sub V W) (t : Code (More W) true) (b : Product V) : Product W :=
  ⟨b.domain.subst σ, b.body.subst (extend σ t)⟩

theorem Product.identity (b : Product V) :
    b.subst (W := V) Code.var fresh = b := by
  have h : Eq (α := Sub (More V) (More V)) (extend Code.var fresh) Code.var := by
    funext q i
    cases q with
    | true => cases i <;> rfl
    | false => rfl
  simp only [subst, h, Code.identity]

theorem Product.compose (σ : Sub V W) (τ : Sub W U)
    (t : Code (More W) true) (u : Code (More U) true) (b : Product V) :
    (b.subst σ t).subst τ u = b.subst (fun i => (σ i).subst τ) (t.subst (extend τ u)) := by
  have h : (fun {q} (i : More V q) => (extend σ t i).subst (extend τ u)) =
      @extend V U (fun i => (σ i).subst τ) (t.subst (extend τ u)) := by
    funext q i
    cases q with
    | true =>
      cases i with
      | none => rfl
      | some i => exact extend_weaken τ u (σ i)
    | false => exact extend_weaken τ u (σ i)
  simp only [subst, Code.compose, h]

variable {X Y Z : Double.{u+1}}

def assign (ρ : Env V X) (f : CodesPi.Space X) : Env (More V) X
  | true, none => f
  | true, some i => ρ i
  | false, i => ρ i

theorem assign_pull (ρ : Env V X) (f : CodesPi.Space X) (g : Hom Y X) :
    Eq (α := Env (More V) Y) (pull (assign ρ f) g) (assign (pull ρ g) (f.comp g)) := by
  funext q i
  cases q with
  | true => cases i <;> rfl
  | false => rfl

theorem assign_weaken (ρ : Env V X) (f : CodesPi.Space X) :
    Eq (α := Env V X) (replace (assign ρ f) weaken) ρ := by funext q i; cases q <;> rfl

theorem assign_extend (ρ : Env W X) (f : CodesPi.Space X) (σ : Sub V W)
    (t : Code (More W) true) :
    Eq (α := Env (More V) X) (replace (assign ρ f) (extend σ t))
      (assign (replace ρ σ) (eval (assign ρ f) t)) := by
  have law {p} (a : Code W p) : eval (assign ρ f) (a.subst weaken) = eval ρ a := by
    rw [eval_subst, assign_weaken]
  funext q i
  cases q with
  | true =>
    cases i with
    | none => rfl
    | some i => exact law (σ i)
  | false => exact law (σ i)

theorem replace_pull (ρ : Env W X) (σ : Sub V W) (g : Hom Y X) :
    Eq (α := Env V Y) (replace (pull ρ g) σ) (pull (replace ρ σ) g) := by
  funext q i
  exact eval_pull ρ g (σ i)

abbrev Slice (d : CodesPi.Space (op X)) := Codes.Extend (lock d)

def under (ρ : Env V X) (d : CodesPi.Space (op X)) (f : CodesPi.Space (Slice d)) :
    Env (More V) (Slice d) := assign (pull ρ (CodesPi.display (lock d))) f

def Product.denote (b : Product V) (ρ : Env V X) (d : CodesPi.Space (op X))
    (_ : eval ρ b.domain = d) (f : CodesPi.Space (Slice d)) : CodesPi.Space X :=
  Opposite.pi d (eval (under ρ d f) b.body)

variable (ρ : Env W X) (d : CodesPi.Space (op X)) (f : CodesPi.Space (Slice d))

theorem Product.decode (b : Product W) (h : eval ρ b.domain = d) :
    embed.comp (b.denote ρ d h f) =
      Codes.pi (a := lock d) (embed.comp (eval (under ρ d f) b.body)) :=
  CodesPi.pi_el (against d) _

theorem Product.denote_subst (σ : Sub V W) (t : Code (More W) true)
    (b : Product V) (h : eval ρ (b.domain.subst σ) = d) :
    (b.subst σ t).denote ρ d h f =
      b.denote (replace ρ σ) d ((eval_subst ρ σ b.domain).symm.trans h)
        (eval (under ρ d f) t) := by
  simp only [denote, subst, eval_subst, under, assign_extend, replace_pull]

theorem pull_twice (g : Hom Y X) (k : Hom Z Y) :
    Eq (α := Env W Z) (pull (pull ρ g) k) (pull ρ (g.comp k)) := by
  funext q i
  cases q <;> rfl

theorem under_pull (g : Hom Y X) :
    Eq (α := Env (More W) (Slice (d.comp (flip g))))
      (under (pull ρ g) (d.comp (flip g)) (f.comp (lift Codes.d (lock d) g)))
      (pull (under ρ d f) (lift Codes.d (lock d) g)) := by
  simp only [under, assign_pull, pull_twice]
  rfl

theorem Product.denote_pull (b : Product W) (h : eval ρ b.domain = d) (g : Hom Y X) :
    b.denote (pull ρ g) (d.comp (flip g)) ((eval_pull ρ g b.domain).trans
      (congrArg (fun a : CodesPi.Space (op X) => a.comp (flip g)) h))
        (f.comp (lift Codes.d (lock d) g)) = (b.denote ρ d h f).comp g := by
  rw [denote, denote, under_pull, eval_pull]
  exact Opposite.pi_pull d (eval (under ρ d f) b.body) g

end
end RSTT.Simplicial.DirectedUniverse.Modal.OpenCodes
