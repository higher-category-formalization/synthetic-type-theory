import Foundation.RSTT.Ordinary.Syntax

/-!
A suffix is tracked by the graph of its reindexing. Each snoc changes
both context lengths. This avoids casts between (m+1)+k and m+(k+1).
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Theory S}

inductive Over {n m l : Nat} (Γ : Ctx S n m) (Θ : Ctx S n l) (σ : TSub S n m l) :
    {k j : Nat} → Ctx S n k → Ctx S n j → TSub S n k j → Type where
  | nil : Over Γ Θ σ Γ Θ σ
  | snoc {k j : Nat} {X : Ctx S n k} {Y : Ctx S n j} {f : TSub S n k j} :
      Over Γ Θ σ X Y f → (A : Ty S n k) →
      Over Γ Θ σ (X.snoc A) (Y.snoc (A.sub f)) (TSub.lift f)

variable {n m l k j r : Nat}
variable {Γ : Ctx S n m} {Θ : Ctx S n l} {σ : TSub S n m l}
  {X : Ctx S n k} {Y : Ctx S n j} {f : TSub S n k j}

def Over.ps {k j : Nat} {X : Ctx S n k} {Y : Ctx S n j} {f : TSub S n k j}
    (d : Over Γ Θ σ X Y f) (ρ : PSub S n r) :
    Over (Γ.ps ρ) (Θ.ps ρ) (TSub.ps ρ σ) (X.ps ρ) (Y.ps ρ) (TSub.ps ρ f) :=
  match d with
  | .nil => .nil
  | .snoc d A => by
    simp only [Ctx.ps, Ty.mixed, TSub.ps_lift]
    exact .snoc (d.ps ρ) _

/-- Factor a lifted composite through the intermediate telescope. -/
structure Factor {i : Nat} (Λ : Ctx S n i) (u : TSub S n m i) (v : TSub S n i l)
    (Γ : Ctx S n m) (Θ : Ctx S n l) (X : Ctx S n k) (Y : Ctx S n j) (f : TSub S n k j) where
  len : Nat
  mid : Ctx S n len
  g : TSub S n k len
  h : TSub S n len j
  first : Over Γ Λ u X mid g
  last : Over Λ Θ v mid Y h
  comp : TSub.comp g h = f

def Over.factor {k j : Nat} {X : Ctx S n k} {Y : Ctx S n j} {f : TSub S n k j}
    {i : Nat} (Λ : Ctx S n i) {u : TSub S n m i} {v : TSub S n i l}
    (e : TSub.comp u v = σ) (d : Over Γ Θ σ X Y f) :
    Factor Λ u v Γ Θ X Y f :=
  match d with
  | .nil => ⟨_, Λ, u, v, .nil, .nil, e⟩
  | .snoc d A => by
    let ih := d.factor Λ e
    refine ⟨_, ih.mid.snoc (A.sub ih.g), TSub.lift ih.g, TSub.lift ih.h, .snoc ih.first A, ?_, ?_⟩
    · have z := ih.last.snoc (A.sub ih.g)
      rw [Ty.sub_comp, ih.comp] at z
      exact z
    · rw [TSub.lift_comp, ih.comp]

/-- Move the newest variable of a lifted prefix into the suffix. -/
def Over.move {k j : Nat} {X : Ctx S n k} {Y : Ctx S n j} {f : TSub S n k j}
    {A : Ty S n m}
    (d : Over (Γ.snoc A) (Θ.snoc (A.sub σ)) (TSub.lift σ) X Y f) :
    Over Γ Θ σ X Y f :=
  match d with
  | .nil => .snoc .nil A
  | .snoc d B => .snoc d.move B

/-- Older variables are inserted beyond all the current de Bruijn indices. -/
def idx (l : Nat) (x : Fin m) : Fin (l+m) :=
  ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_left m l)⟩

def front (l : Nat) : TSub S n m (l+m) := fun i => .var (idx l i)

def Ctx.pre (Θ : Ctx S n l) {m : Nat} : Ctx S n m → Ctx S n (l+m)
  | .nil => Θ
  | .snoc Γ A => (Ctx.pre Θ Γ).snoc (A.sub (front l))

theorem Ctx.pre_ps (ρ : PSub S n r) :
    (Ctx.pre Θ Γ).ps ρ = Ctx.pre (Θ.ps ρ) (Γ.ps ρ) := by
  induction Γ with
  | nil => rfl
  | snoc Γ A ih => simp only [pre, ps, ih, Ty.mixed]; rfl

theorem Ctx.pre_lookup (x : Fin m) :
    (Ctx.pre Θ Γ).lookup (idx l x) = (Γ.lookup x).sub (front l) := by
  induction Γ with
  | nil => exact Fin.elim0 x
  | snoc Γ A ih =>
    cases x using Fin.cases with
    | zero =>
      change (A.sub (front l)).sub TSub.shift = (A.sub TSub.shift).sub (front l)
      rw [Ty.sub_comp, Ty.sub_comp]; rfl
    | succ i =>
      change ((Ctx.pre Θ Γ).lookup (idx l i)).sub TSub.shift =
        ((Γ.lookup i).sub TSub.shift).sub (front l)
      rw [ih, Ty.sub_comp, Ty.sub_comp]; rfl

theorem front_lift : TSub.lift (front (S := S) (n := n) (m := m) l) = front l := by
  funext x
  cases x using Fin.cases <;> rfl

/-- An arbitrary suffix over the empty source prefix is just left weakening. -/
theorem Over.empty {σ : TSub S n 0 l} (d : Over .nil Θ σ X Y f) :
    (⟨j, Y, f⟩ : Σ i, Ctx S n i × TSub S n k i) = ⟨l+k, Ctx.pre Θ X, front l⟩ := by
  induction d with
  | nil =>
    have h : σ = front l := funext fun i => Fin.elim0 i
    rw [h]; rfl
  | @snoc k j X Y f _ A ih =>
    let step (z : Σ i, Ctx S n i × TSub S n k i) : Σ i, Ctx S n i × TSub S n (k+1) i :=
      ⟨z.1+1, z.2.1.snoc (A.sub z.2.2), TSub.lift z.2.2⟩
    have e := congrArg step ih
    simp only [step, front_lift] at e
    exact e

/-- The square compares prefixing before and after a substitution. -/
def Square (r : Nat) (σ : TSub S n m l) (τ : TSub S n (r+m) (r+l)) :=
  TSub.comp (front r) τ = TSub.comp σ (front r)

theorem Square.one (r : Nat) (a : Tm S n m) :
    Square r (TSub.one a) (TSub.one (a.sub (front r))) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem Square.lift {τ : TSub S n (r+m) (r+l)} (h : Square r σ τ) :
    Square r (TSub.lift σ) (TSub.lift τ) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    have e : τ (idx r i) = (σ i).sub (front r) := congrFun h i
    change (τ (idx r i)).ren Fin.succ = ((σ i).ren Fin.succ).sub (front r)
    rw [e, Tm.shift_eq, Tm.shift_eq, Tm.sub_comp, Tm.sub_comp]; rfl

def Over.pre {k j : Nat} {X : Ctx S n k} {Y : Ctx S n j} {f : TSub S n k j}
    (Λ : Ctx S n r) {τ : TSub S n (r+m) (r+l)} (h : Square r σ τ)
    (d : Over Γ Θ σ X Y f) :
    Σ g, Over (Ctx.pre Λ Γ) (Ctx.pre Λ Θ) τ (Ctx.pre Λ X) (Ctx.pre Λ Y) g × PLift (Square r f g) :=
  match d with
  | .nil => ⟨_, .nil, ⟨h⟩⟩
  | @Over.snoc _ _ _ _ _ _ _ _ _ _ _ f d A => by
    obtain ⟨g, d, ⟨e⟩⟩ := d.pre Λ h
    refine ⟨TSub.lift g, ?_, ⟨e.lift⟩⟩
    have a := d.snoc (A.sub (front r))
    have t : (A.sub (front r)).sub g = (A.sub f).sub (front r) := by
      rw [Ty.sub_comp, Ty.sub_comp, show TSub.comp (front r) g = TSub.comp f (front r) from e]
    rw [t] at a
    exact a

end RSTT.Ordinary
