import ModalSpaces

/-!
# Open space codes

There are variables in each variance. A function type reverses the variance of
its domain. Both variables and compound codes admit simultaneous substitution.
-/
namespace RSTT.Simplicial.DirectedUniverse.Modal.OpenCodes
open Transfer Transfer.Double Transfer.Reedy Families Families.Universe Split
open UniverseExtension RSTT.Simplicial.DirectedUniverse.Modal.Opposite
universe u v w
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

abbrev Names := Bool → Type v

inductive Code (V : Names) : Bool → Type _ where
  | var {p} : V p → Code V p
  | arr {p} : Code V (!p) → Code V p → Code V p

variable {V W U : Names.{v}} {p : Bool}

abbrev Sub (V W : Names) := ∀ {p}, V p → Code W p

def Code.subst (σ : Sub V W) {p} : Code V p → Code W p
  | .var i => σ i
  | .arr a b => .arr (a.subst σ) (b.subst σ)

@[simp] theorem Code.identity (a : Code V p) : a.subst (W := V) Code.var = a := by
  induction a with
  | var => rfl
  | arr _ _ ha hb => exact congrArg₂ Code.arr ha hb

theorem Code.compose (σ : Sub V W) (τ : Sub W U) (a : Code V p) :
    (a.subst σ).subst τ = a.subst (fun i => (σ i).subst τ) := by
  induction a with
  | var => rfl
  | arr _ _ ha hb => exact congrArg₂ Code.arr ha hb

def ctx (X : Double.{u+1}) : Bool → Double.{u+1}
  | true => X
  | false => op X

variable {X Y Z : Double.{u+1}}

def change (g : Hom Y X) : ∀ p, Hom (ctx Y p) (ctx X p)
  | true => g
  | false => flip g

/-- Pull a code in the other variance back to the reversed context. -/
def switch (X : Double.{u+1}) : ∀ p, Hom (op (ctx X p)) (ctx X (!p))
  | true => .id (op X)
  | false => unturn (.id (op X))

theorem switch_change (g : Hom Y X) (p : Bool) :
    (switch X p).comp (flip (change g p)) = (change g (!p)).comp (switch Y p) := by
  cases p <;> rfl

abbrev Env (V : Names) (X : Double.{u+1}) :=
  ∀ {p}, V p → CodesPi.Space (ctx X p)

def pull (ρ : Env V X) (g : Hom Y X) : Env V Y :=
  fun {p} i => (ρ i).comp (change g p)

def homCode (a : CodesPi.Space (op X)) (b : CodesPi.Space X) : CodesPi.Space X :=
  Opposite.pi a (b.comp (CodesPi.display (lock a)))

theorem homCode_pull (a : CodesPi.Space (op X)) (b : CodesPi.Space X) (g : Hom Y X) :
    homCode (a.comp (flip g)) (b.comp g) = (homCode a b).comp g :=
  Opposite.pi_pull a (b.comp (CodesPi.display (lock a))) g

def eval (ρ : Env V X) {p} : Code V p → CodesPi.Space (ctx X p)
  | .var i => ρ i
  | .arr a b => homCode ((eval ρ a).comp (switch X _)) (eval ρ b)

def replace (ρ : Env W X) (σ : Sub V W) : Env V X := fun i => eval ρ (σ i)

theorem eval_subst (ρ : Env W X) (σ : Sub V W) (a : Code V p) :
    eval ρ (a.subst σ) = eval (replace ρ σ) a := by
  induction a with
  | var => rfl
  | arr a b ha hb => simp only [Code.subst, eval, ha, hb]

theorem eval_pull (ρ : Env V X) (g : Hom Y X) (a : Code V p) :
    eval (pull ρ g) a = (eval ρ a).comp (change g p) := by
  induction a with
  | var => rfl
  | @arr p a b ha hb =>
    rw [eval, eval, ha, hb, ← homCode_pull]
    cases p <;> rfl

def El (ρ : Env V X) (a : Code V true) := CodesPi.El (eval ρ a)
def index (ρ : Env V X) (a : Code V false) := lock (Γ := X) (eval ρ a)

theorem el_subst (ρ : Env W X) (σ : Sub V W) (a : Code V true) :
    El ρ (a.subst σ) = El (replace ρ σ) a := congrArg CodesPi.El (eval_subst ρ σ a)

theorem el_pull (ρ : Env V X) (g : Hom Y X) (a : Code V true) :
    El (pull ρ g) a = (El ρ a).pull g :=
  congrArg (fun k : CodesPi.Space Y => CodesPi.El k) (eval_pull ρ g a)

theorem index_subst (ρ : Env W X) (σ : Sub V W) (a : Code V false) :
    index ρ (a.subst σ) = index (replace ρ σ) a :=
  congrArg (lock (Γ := X)) (eval_subst ρ σ a)

theorem index_pull (ρ : Env V X) (g : Hom Y X) (a : Code V false) :
    index (pull ρ g) a = (index ρ a).comp g :=
  congrArg (lock (Γ := Y)) (eval_pull ρ g a)

end
end RSTT.Simplicial.DirectedUniverse.Modal.OpenCodes
