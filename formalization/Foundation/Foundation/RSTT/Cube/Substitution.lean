import Foundation.RSTT.Cube.Syntax

/-!
# Renaming and simultaneous substitution of points

The direction of each map is from variables in the expression being
substituted into to expressions in the new context. Thus `comp σ τ` first
applies σ, then τ. All equations here relate raw syntax in Lean. The
terminal and product laws of Figure 2 instead yield equality topes.
-/
namespace RSTT

abbrev Ren (n m : Nat) := Fin n → Fin m
abbrev PSub (S : Signature) (n m : Nat) := Fin n → Point S m

variable {S : Signature} {n m k l : Nat}

namespace Ren

def comp (r : Ren n m) (s : Ren m k) : Ren n k := s ∘ r

def weaken : Ren n (n+1) := Fin.succ

def lift (r : Ren n m) : Ren (n+1) (m+1) :=
  Fin.cases 0 (fun i => (r i).succ)

/-- Transpose the two newest point variables. -/
def exchange : Ren (n+2) (n+2) :=
  Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))

/-- Identify two adjacent copies of the same variable. -/
def contract : Ren (n+2) (n+1) := Fin.cases 0 id

@[simp] theorem lift_zero (r : Ren n m) : lift r 0 = 0 := rfl

@[simp] theorem lift_succ (r : Ren n m) (i : Fin n) :
    lift r i.succ = (r i).succ := rfl

@[simp] theorem lift_id : lift (n := n) id = id := by
  funext i
  cases i using Fin.cases <;> rfl

theorem lift_comp (r : Ren n m) (s : Ren m k) :
    comp (lift r) (lift s) = lift (comp r s) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem weaken_lift (r : Ren n m) :
    comp weaken (lift r) = comp r weaken := rfl

@[simp] theorem id_comp (r : Ren n m) : comp id r = r := rfl
@[simp] theorem comp_id (r : Ren n m) : comp r id = r := rfl

theorem comp_assoc (r : Ren n m) (s : Ren m k) (t : Ren k l) :
    comp (comp r s) t = comp r (comp s t) := rfl

end Ren

def Point.subst (σ : PSub S n m) : Point S n → Point S m
  | .var i => σ i
  | .unit => .unit
  | .pair s t => .pair (s.subst σ) (t.subst σ)
  | .fst t => .fst (t.subst σ)
  | .snd t => .snd (t.subst σ)
  | .const c => .const c

namespace PSub

def ofRen (r : Ren n m) : PSub S n m := fun i => .var (r i)

def comp (σ : PSub S n m) (τ : PSub S m k) : PSub S n k :=
  fun i => (σ i).subst τ

def weaken : PSub S n (n+1) := ofRen Ren.weaken

/-- Extend at a fresh point, weakening the old substitution images. -/
def lift (σ : PSub S n m) : PSub S (n+1) (m+1) :=
  Fin.cases (.var 0) (fun i => (σ i).subst weaken)

/-- Substitute for the newest variable only. -/
def single (s : Point S n) : PSub S (n+1) n := Fin.cases s .var

@[simp] theorem single_zero (s : Point S n) : single s 0 = s := rfl

@[simp] theorem single_succ (s : Point S n) (i : Fin n) :
    single s i.succ = .var i := rfl

@[simp] theorem lift_zero (σ : PSub S n m) : lift σ 0 = .var 0 := rfl

@[simp] theorem lift_succ (σ : PSub S n m) (i : Fin n) :
    lift σ i.succ = (σ i).subst weaken := rfl

theorem ofRen_comp (r : Ren n m) (s : Ren m k) :
    comp (ofRen (S := S) r) (ofRen s) = ofRen (Ren.comp r s) := rfl

theorem ofRen_lift (r : Ren n m) :
    ofRen (S := S) (Ren.lift r) = lift (ofRen r) := by
  funext i
  cases i using Fin.cases <;> rfl

@[simp] theorem lift_id :
    lift (Point.var (S := S) (n := n)) = Point.var := by
  funext i
  cases i using Fin.cases <;> rfl

theorem weaken_lift (σ : PSub S n m) :
    comp weaken (lift σ) = comp σ weaken := rfl

@[simp] theorem weaken_single (s : Point S n) :
    comp weaken (single s) = Point.var := rfl

end PSub

namespace Point

def rename (r : Ren n m) (p : Point S n) := p.subst (.ofRen r)

@[simp] theorem subst_id (p : Point S n) : p.subst Point.var = p := by
  induction p <;> simp [subst, *]

theorem subst_comp (p : Point S n) (σ : PSub S n m) (τ : PSub S m k) :
    (p.subst σ).subst τ = p.subst (PSub.comp σ τ) := by
  induction p <;> simp [subst, PSub.comp, *]

@[simp] theorem rename_id (p : Point S n) : p.rename id = p := p.subst_id

theorem rename_comp (p : Point S n) (r : Ren n m) (s : Ren m k) :
    (p.rename r).rename s = p.rename (Ren.comp r s) :=
  p.subst_comp (.ofRen r) (.ofRen s)

theorem rename_subst (p : Point S n) (r : Ren n m) (σ : PSub S m k) :
    (p.rename r).subst σ = p.subst (σ ∘ r) :=
  p.subst_comp (.ofRen r) σ

theorem subst_rename (p : Point S n) (σ : PSub S n m) (r : Ren m k) :
    (p.subst σ).rename r = p.subst (fun i => (σ i).rename r) :=
  p.subst_comp σ (.ofRen r)

@[simp] theorem weaken_single (p s : Point S n) :
    (p.subst .weaken).subst (.single s) = p := by
  rw [subst_comp, PSub.weaken_single, subst_id]

end Point

namespace PSub

@[simp] theorem id_comp (σ : PSub S n m) : comp Point.var σ = σ := rfl

@[simp] theorem comp_id (σ : PSub S n m) : comp σ Point.var = σ :=
  funext fun i => (σ i).subst_id

theorem comp_assoc (σ : PSub S n m) (τ : PSub S m k) (υ : PSub S k l) :
    comp (comp σ τ) υ = comp σ (comp τ υ) :=
  funext fun i => (σ i).subst_comp τ υ

theorem lift_comp (σ : PSub S n m) (τ : PSub S m k) :
    comp (lift σ) (lift τ) = lift (comp σ τ) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change ((σ i).subst weaken).subst (lift τ) = ((σ i).subst τ).subst weaken
    rw [Point.subst_comp, Point.subst_comp, weaken_lift]

/-- Naturality of substitution for a fresh point. Used by the equality
eliminator, whose motive lives in an extended cube context. -/
theorem lift_single (σ : PSub S n m) (s : Point S n) :
    comp (lift σ) (single (s.subst σ)) = comp (single s) σ := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact (σ i).weaken_single _

end PSub

theorem Point.lift_single (p : Point S (n+1)) (σ : PSub S n m) (s : Point S n) :
    (p.subst (.lift σ)).subst (.single (s.subst σ)) = (p.subst (.single s)).subst σ := by
  rw [Point.subst_comp, Point.subst_comp, PSub.lift_single]

/-- A typed renaming preserves the sort of each variable. -/
def TypedRen (Ξ : CubeCtx S n) (Υ : CubeCtx S m) (r : Ren n m) :=
  ∀ i, Υ (r i) = Ξ i

/-- Simultaneous substitution maps each variable to a point of its sort. -/
def TypedSub (Ξ : CubeCtx S n) (Υ : CubeCtx S m) (σ : PSub S n m) :=
  ∀ i, Typed Υ (σ i) (Ξ i)

variable {Ξ : CubeCtx S n} {Υ : CubeCtx S m} {Ζ : CubeCtx S k}
  {r : Ren n m} {s : Ren m k} {σ : PSub S n m} {τ : PSub S m k}

namespace TypedRen

theorem id (Ξ : CubeCtx S n) : TypedRen Ξ Ξ _root_.id := fun _ => rfl

theorem comp (hr : TypedRen Ξ Υ r) (hs : TypedRen Υ Ζ s) :
    TypedRen Ξ Ζ (Ren.comp r s) := fun i => (hs (r i)).trans (hr i)

theorem lift (hr : TypedRen Ξ Υ r) (I : Cube S) :
    TypedRen (Ξ.push I) (Υ.push I) (Ren.lift r) := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact hr i

theorem weaken (Ξ : CubeCtx S n) (I : Cube S) :
    TypedRen Ξ (Ξ.push I) Ren.weaken := fun _ => rfl

theorem exchange (Ξ : CubeCtx S n) (I J : Cube S) :
    TypedRen ((Ξ.push I).push J) ((Ξ.push J).push I) Ren.exchange := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem contract (Ξ : CubeCtx S n) (I : Cube S) :
    TypedRen ((Ξ.push I).push I) (Ξ.push I) Ren.contract := by
  intro i
  cases i using Fin.cases <;> rfl

theorem toSub (hr : TypedRen Ξ Υ r) : TypedSub Ξ Υ (.ofRen r) := by
  intro i
  rw [← hr i]
  exact .var _

end TypedRen

theorem Typed.subst {p : Point S n} {I : Cube S}
    (d : Typed Ξ p I) (h : TypedSub Ξ Υ σ) : Typed Υ (p.subst σ) I := by
  induction d with
  | var i => exact h i
  | unit => exact .unit
  | pair _ _ ih jh => exact .pair ih jh
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | const c => exact .const c

theorem Typed.rename {p : Point S n} {I : Cube S}
    (d : Typed Ξ p I) (h : TypedRen Ξ Υ r) : Typed Υ (p.rename r) I :=
  d.subst h.toSub

namespace TypedSub

theorem id (Ξ : CubeCtx S n) : TypedSub Ξ Ξ Point.var := fun i => .var i

theorem comp (hσ : TypedSub Ξ Υ σ) (hτ : TypedSub Υ Ζ τ) :
    TypedSub Ξ Ζ (PSub.comp σ τ) := fun i => (hσ i).subst hτ

theorem weaken (Ξ : CubeCtx S n) (I : Cube S) :
    TypedSub Ξ (Ξ.push I) .weaken := (TypedRen.weaken Ξ I).toSub

theorem lift (hσ : TypedSub Ξ Υ σ) (I : Cube S) :
    TypedSub (Ξ.push I) (Υ.push I) (.lift σ) := by
  intro i
  cases i using Fin.cases with
  | zero => exact .var 0
  | succ i => exact (hσ i).subst (weaken Υ I)

theorem single {s : Point S n} {I : Cube S} (hs : Typed Ξ s I) :
    TypedSub (Ξ.push I) Ξ (.single s) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hs
  | succ i => exact .var i

/-- Instantiate the sole point in a shape judgment. -/
theorem singleton {s : Point S n} {I : Cube S} (hs : Typed Ξ s I) :
    TypedSub (CubeCtx.single I) Ξ (fun _ => s) := fun _ => hs

end TypedSub

end RSTT
