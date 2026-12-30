import AbstractSoundness.Shapes

/-!
# The classifying model represents prescribed-boundary sections

The right side uses restriction along a morphism of the context
category. Its input can be any element of the term fiber. Both
directions are unique after passage to judgmental equality.
-/
namespace RSTT.Classifying
open Ordinary
variable {S : Signature} {T : Theory S} {Γ Δ : Context T}
local notation "⟦" t "⟧" => Quotient.mk inferInstance t

abbrev Fiber (A : Code Γ) := (model T).At (Γ := Γ) ⟦A⟧

theorem represent_term (A : Code Γ) (x : Fiber A) :
    ∃ a, ∃ d : HasType Γ.base Γ.tel a A.expr, term A d = x := by
  obtain ⟨v, h⟩ := x
  induction v using Quotient.inductionOn with
  | _ v =>
    obtain ⟨e⟩ := Quotient.exact h
    exact ⟨v.expr, .conv v.ok e, Subtype.ext (Quotient.sound
      ⟨⟨.tySym e, .refl (.conv v.ok e)⟩⟩)⟩

namespace Extension

variable {I : Cube S} {φ ψ : Shape I}
  {F : Ty S (Γ.n + 1) Γ.m} {a : Tm S (Γ.n + 1) Γ.m}

abbrev Datum (Γ : Context T) (φ ψ : Shape I)
    (F : Ty S (Γ.n + 1) Γ.m) (a : Tm S (Γ.n + 1) Γ.m) :=
  ExtensionData Γ.base Γ.tel φ ψ F a

variable (h : Datum Γ φ ψ F a)

def total (h : Datum Γ φ ψ F a) : Code Γ := ⟨.ext φ ψ F a, h.form⟩
def family (h : Datum Γ φ ψ F a) : Code (Γ.over ψ) := ⟨F, h.family⟩

/-- Equality in the typed term presheaf after restriction to the boundary. -/
def Compatible (h : Datum Γ φ ψ F a) (y : Fiber (family h)) : Prop :=
  subTm y.val ⟦restriction Γ h.inclusion⟧ =
    ⟦(⟨a, F, h.boundary⟩ : Value (Γ.over φ))⟧

def Evaluates (h : Datum Γ φ ψ F a) (x : Fiber (total h)) (y : Fiber (family h)) : Prop :=
  ∃ f, ∃ u : HasType Γ.base Γ.tel f (.ext φ ψ F a),
    term (total h) u = x ∧ term (family h) u.openSection = y

theorem compatible_iff {b : Tm S (Γ.n + 1) Γ.m}
    (d : HasType (Γ.base.over ψ) (Γ.tel.ps .weaken) b F) :
    Compatible h (term (family h) d) ↔
      Nonempty (TmEq (Γ.base.over φ) (Γ.tel.ps .weaken) b a F) := by
  let r : Code (Γ.over φ) := ⟨F, h.boundary.regular.out⟩
  let u := d.restrict Γ.wf.wf h.inclusion
  have q : subTm (term (family h) d).val ⟦restriction Γ h.inclusion⟧ =
      (term r u).val := by
    refine Quotient.sound ⟨Value.same ?_ ?_⟩
    · change (F.ps Point.var).sub Tm.var = F
      rw [Ty.ps_id, Ty.sub_id]
    · change (b.ps Point.var).sub Tm.var = b
      rw [Tm.ps_id, Tm.sub_id]
  unfold Compatible
  rw [q, ← term_eq_iff r u h.boundary]
  exact ⟨fun k => Subtype.ext k, fun k => congrArg Subtype.val k⟩

/-- Existence and uniqueness of evaluation into the full family. -/
theorem evaluate (x : Fiber (total h)) :
    ∃ y, Compatible h y ∧ Evaluates h x y ∧ ∀ z, Evaluates h x z → z = y := by
  obtain ⟨f, u, rfl⟩ := represent_term (total h) x
  let d : HasType Γ.base Γ.tel f (.ext φ ψ F a) := u
  refine ⟨term (family h) d.openSection, (compatible_iff h d.openSection).mpr
    ⟨d.openBoundary Γ.wf.wf⟩, ⟨f, d, rfl, rfl⟩, ?_⟩
  rintro _ ⟨g, v, k, rfl⟩
  obtain ⟨e⟩ := (term_eq_iff (total h) v d).mp k
  exact (term_eq_iff (family h) v.openSection d.openSection).mpr ⟨Derivation.openEq e⟩

/-- Exactly the sections with the specified boundary lift to the display. -/
theorem abstract_section (y : Fiber (family h)) (k : Compatible h y) :
    ∃ x, Evaluates h x y ∧ ∀ z, Evaluates h z y → z = x := by
  obtain ⟨b, d, rfl⟩ := represent_term (family h) y
  obtain ⟨e⟩ := (compatible_iff h d).mp k
  let u := h.intro d e
  refine ⟨term (total h) u, ⟨_, u, rfl,
    (term_eq_iff (family h) u.openSection d).mpr ⟨h.openIntro d e⟩⟩, ?_⟩
  rintro _ ⟨g, v, rfl, t⟩
  obtain ⟨l⟩ := (term_eq_iff (family h) v.openSection d).mp t
  exact (term_eq_iff (total h) v u).mpr
    ⟨.trans (.extEta v) (h.congr l (v.openBoundary Γ.wf.wf))⟩

/-- Reindex the complete body and its boundary at the same time. -/
def pull (h : Datum Γ φ ψ F a) (f : Arrow Δ Γ) :
    Datum Δ φ ψ ((f.over ψ).ty F) ((f.over φ).tm a) :=
  ⟨h.inclusion, Δ.wf, h.family.reindex (f.over ψ).ok, h.boundary.reindex (f.over φ).ok⟩

def totalPull (f : Arrow Δ Γ) (x : Fiber (total h)) : Fiber (total (pull h f)) :=
  ⟨subTm x.val ⟦f⟧, by
    refine ((model T).reindex x ⟦f⟧).property.trans ?_
    exact Quotient.sound ⟨Code.same rfl⟩⟩

def familyPull (f : Arrow Δ Γ) (y : Fiber (family h)) : Fiber (family (pull h f)) :=
  ⟨subTm y.val (over ψ ⟦f⟧), by
    refine ((model T).reindex y (over ψ ⟦f⟧)).property.trans ?_
    exact Quotient.sound ⟨Code.same rfl⟩⟩

theorem natural (f : Arrow Δ Γ) {x : Fiber (total h)} {y : Fiber (family h)}
    (e : Evaluates h x y) :
    Evaluates (pull h f) (totalPull h f x) (familyPull h f y) := by
  obtain ⟨b, u, rfl, rfl⟩ := e
  let d : HasType Δ.base Δ.tel (f.tm b)
      (.ext φ ψ ((f.over ψ).ty F) ((f.over φ).tm a)) := u.reindex f.ok
  refine ⟨f.tm b, d, Subtype.ext (Quotient.sound ⟨Value.same rfl rfl⟩), Subtype.ext (Quotient.sound ⟨Value.same rfl ?_⟩)⟩
  change (f.tm b).openSection = (f.over ψ).tm b.openSection
  simp only [Tm.openSection, Arrow.tm, Arrow.over, Tm.ps, Tm.sub, Tm.mixed,
    Tm.ps_comp, PSub.weaken_lift]
  rfl

end Extension
end RSTT.Classifying
