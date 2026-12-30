import Foundation.RSTT.Displayed.Derived.Extension

/-!
# Reducing general point comparison to the generic diagonal

All inputs and outputs are derivations in A. The three structures are
premises for transformations, never additional constructors of A.
-/
namespace RSTT.Displayed

variable {S : Signature} {T : Theory S} {n : Nat} {B : Base T n}
  {I : Cube S} {ψ : Shape I} {s t : Point S n} {F : Ty S (n+1) 0}

/-- Shape-relative point comparison with arbitrary dependent ordinary context. -/
structure On (T : Theory S) {I : Cube S} (ψ : Shape I) where
  apply : ∀ {n m : Nat} {B : Base T n} {s t : Point S n}
    {Γ : Ctx S (n+1) m} {a : Tm S (n+1) m} {A : Ty S (n+1) m},
    Typed B.cube s I → Typed B.cube t I →
    Holds B (ψ.atPoint s) → Holds B (ψ.atPoint t) → Holds B (.eq s t) →
    HasType (B.over ψ) Γ a A →
    TmEq B (Γ.ps (.single s)) (a.ps (.single s)) (a.ps (.single t)) (A.ps (.single s))

/-- The additional ordinary variable is the section itself. -/
def slot (ψ : Shape I) (F : Ty S (n+1) 0) : Ctx S n 1 :=
  Ctx.nil.snoc (.shapePi ψ F)

/-- Pull the family into the one-variable context under its point binder. -/
def shifted (F : Ty S (n+1) 0) : Ty S (n+1) 1 := F.sub (TSub.ps .weaken TSub.shift)

/-- E₁ only compares the sole variable. It requires a fiber conversion. -/
structure One (T : Theory S) {I : Cube S} (ψ : Shape I) where
  apply : ∀ {n : Nat} {B : Base T n}
    {s t : Point S n} {F : Ty S (n+1) 0},
    IsType (B.over ψ) .nil F → Typed B.cube s I → Typed B.cube t I →
    Holds B (ψ.atPoint s) → Holds B (ψ.atPoint t) → Holds B (.eq s t) →
    TyEq B .nil (F.ps (.single s)) (F.ps (.single t)) →
    TmEq B (slot ψ F) (.eval (.var 0) s) (.eval (.var 0) t) ((shifted F).ps (.single s))

/-- Substitute the closed section by (*) with empty suffix. -/
def One.closed (h : One T ψ) {f : Tm S n 0} (d : HasType B .nil f (.shapePi ψ F))
    (hs : Typed B.cube s I) (ht : Typed B.cube t I)
    (p : Holds B (ψ.atPoint s)) (q : Holds B (ψ.atPoint t)) (e : Holds B (.eq s t))
    (c : TyEq B .nil (F.ps (.single s)) (F.ps (.single t))) :
    TmEq B .nil (.eval f s) (.eval f t) (F.ps (.single s)) := by
  have z := Derivation.star d .nil (h.apply d.regular.out.openExt.family hs ht p q e c)
  rw [shifted, ← Ty.point_sub, Ty.sub_comp] at z
  change TmEq B .nil (.eval f s) (.eval f t) ((F.ps (.single s)).sub Tm.var) at z
  rw [Ty.sub_id] at z
  exact z

namespace Diagonal

def base (B : Base T n) (ψ : Shape I) : Base T (n+2) :=
  ((B.over ψ).over ψ).add (.eq (.var 1) (.var 0))

def forget : PSub S n (n+2) := PSub.comp .weaken .weaken
def assign (s t : Point S n) : PSub S (n+2) n := PSub.comp (.lift (.single s)) (.single t)

theorem cancel (s t : Point S n) : PSub.comp forget (assign s t) = Point.var := rfl
theorem first (s t : Point S n) : (Point.var 1).subst (assign s t) = s :=
  Point.weaken_single s t
theorem second (s t : Point S n) : (Point.var 0).subst (assign s t) = t := rfl

def enter (w : WF B.cube B.faces) (ψ : Shape I) :
    BaseMap B (base B ψ) forget := by
  let u := BaseMap.enter (B := B) w ψ
  let v := u.comp (.enter u.wf ψ)
  have e : Form ((B.over ψ).over ψ).cube (.eq (.var 1) (.var 0)) := .eq (.var 1) (.var 0)
  exact ⟨v.typed, v.wf.cons e, fun _ i => (v.faces _ i).weaken e⟩

def specialize (hs : Typed B.cube s I) (ht : Typed B.cube t I)
    (p : Holds B (ψ.atPoint s)) (q : Holds B (ψ.atPoint t)) (e : Holds B (.eq s t)) :
    BaseMap (base B ψ) B (assign s t) := by
  let left := BaseMap.member hs p
  let right := BaseMap.member ht q
  let step := (left.over ψ).comp right
  refine ⟨step.typed, e.context, ?_⟩
  intro r i
  cases i with
  | here =>
    rw [Tope.subst, first, second]
    exact e
  | there i => exact step.faces _ i

end Diagonal

open Diagonal

/-- G always uses fresh points 1 and 0. The family predates both.
There is no assumed comparison of its fibers. -/
structure Generic (T : Theory S) {I : Cube S} (ψ : Shape I) where
  apply : ∀ {n : Nat} {B : Base T n} {F : Ty S (n+1) 0},
    WF B.cube B.faces → IsType (B.over ψ) .nil F →
    TmEq (base B ψ) ((slot ψ F).ps forget)
      (.eval (.var 0) (.var 1)) (.eval (.var 0) (.var 0))
      (((shifted F).ps (.lift forget)).ps (.single (.var 1)))

def On.generic (h : On T ψ) : Generic T ψ where
  apply := by
    intro n B F w d
    let u := enter (B := B) w ψ
    have left : Holds (base B ψ) (ψ.atPoint (.var 1)) := by
      have k := bySlot (T := T) u.wf (.there (.there .here))
      rw [Shape.atPoint_subst] at k
      exact k
    have right : Holds (base B ψ) (ψ.atPoint (.var 0)) := bySlot u.wf (.there .here)
    have eq : Holds (base B ψ) (.eq (.var 1) (.var 0)) := bySlot u.wf .here
    let w₀ := Derivation.nil (B := B) w
    let v : HasType B (slot ψ F) (.var 0) (.shapePi ψ (shifted F)) :=
      .var (.snoc w₀ (emptyData w₀ d).form) 0
    have a : HasType (base B ψ) ((slot ψ F).ps forget) (.var 0)
        (.shapePi ψ ((shifted F).ps (.lift forget))) := v.rebase u
    have k := h.apply (.var 1) (.var 0) left right eq a.openSection
    simp only [Ctx.ps_comp, Tm.openSection, Tm.ps] at k
    exact k

/-- The conversion input of E₁ is unused in this direction. -/
def Generic.one (h : Generic T ψ) : One T ψ where
  apply := by
    intro n B s t F d hs ht p q e _
    have k := (h.apply e.context d).rebase (specialize hs ht p q e)
    simp only [Judgment.ps, Tm.ps, first, second, Ctx.ps_comp, cancel, Ctx.ps_id] at k
    rw [Ty.point_ps, Ty.ps_comp (shifted F), PSub.lift_comp, cancel, PSub.lift_id,
      Ty.ps_id, first] at k
    exact k

end RSTT.Displayed
