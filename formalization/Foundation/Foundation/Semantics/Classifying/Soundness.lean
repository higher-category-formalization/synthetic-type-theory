import Foundation.Semantics.Classifying.Comprehension
import Foundation.Semantics.Classifying.Realization

/-!
# Relative interpretation of open derivations

The hypothesis is an actual functor on the classifying context category
preserving display pullbacks. A caller needs one classifier for the
result type. All semantic terms are read from sections.
-/
namespace RSTT.Classifying
open Ordinary Semantics
variable {S : Signature} {T : Language S} {Γ Δ : Context T}
  {A : Code Γ} {a b : Tm S Γ.n Γ.m}

local notation "⟦" t "⟧" => Quotient.mk inferInstance t

/-- Two different formation proofs give the same code. -/
theorem code_eq_iff (A B : Code Γ) : ⟦A⟧ = ⟦B⟧ ↔ Nonempty (Code.Agree A B) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

/-- No choice is required to form the quotient of a given typing. -/
def term (A : Code Γ) (d : HasType Γ.base Γ.tel a A.expr) : (model T).At (Γ := Γ) ⟦A⟧ :=
  ⟨⟦(⟨a, A.expr, d⟩ : Value Γ)⟧, Quotient.sound ⟨Code.same rfl⟩⟩

theorem term_eq_iff (A : Code Γ) (x : HasType Γ.base Γ.tel a A.expr)
    (y : HasType Γ.base Γ.tel b A.expr) :
    term A x = term A y ↔ Nonempty (TmEq Γ.base Γ.tel a b A.expr) := by
  constructor
  · intro h
    have q : ⟦(⟨a, A.expr, x⟩ : Value Γ)⟧ = ⟦(⟨b, A.expr, y⟩ : Value Γ)⟧ :=
      congrArg Subtype.val h
    obtain ⟨e⟩ := Quotient.exact q
    exact ⟨e.eq⟩
  · rintro ⟨e⟩
    exact Subtype.ext (Quotient.sound ⟨⟨.tyRefl A.ok, e⟩⟩)

theorem term_pull (A : Code Γ) (d : HasType Γ.base Γ.tel a A.expr) (f : Arrow Δ Γ) :
    term (A.pull f) (a := f.tm a) (d.reindex f.ok) =
      (model T).reindex (term A d) ⟦f⟧ := rfl

universe o h t s
variable {M : CwF.{o,h,t,s}} {D : Realization (model T) M}

abbrev Name (D : Realization (model T) M) (A : Code Γ) :=
  D.Classifier (X := Γ) ⟦A⟧

noncomputable def interpret (r : Name D A) (x : HasType Γ.base Γ.tel a A.expr) :=
  r.interpret (term A x)

theorem sound (r : Name D A) (x : HasType Γ.base Γ.tel a A.expr)
    (y : HasType Γ.base Γ.tel b A.expr) (e : TmEq Γ.base Γ.tel a b A.expr) :
    interpret r x = interpret r y :=
  congrArg r.interpret ((term_eq_iff A x y).mpr ⟨e⟩)

theorem independent (r : Name D A) (x y : HasType Γ.base Γ.tel a A.expr) :
    interpret r x = interpret r y := sound r x y (.refl x)

theorem natural (r : Name D A) (x : HasType Γ.base Γ.tel a A.expr) (f : Arrow Δ Γ) :
    interpret (A := A.pull f) (a := f.tm a) (r.pull ⟦f⟧ _ rfl) (x.reindex f.ok) =
      M.reindex (interpret r x) (D.map ⟦f⟧) :=
  r.interpret_pull (term A x) ⟦f⟧

/-- Two mixed substitutions, including the shape-relative point case,
give the same target interpretation after transport. -/
theorem substitution_congr (r : Name D A) (x : HasType Γ.base Γ.tel a A.expr)
    {f g : Arrow Δ Γ} (e : f.Agree g) :
    (interpret (A := A.pull f) (a := f.tm a) (r.pull ⟦f⟧ _ rfl) (x.reindex f.ok)).val =
      (interpret (A := A.pull g) (a := g.tm a) (r.pull ⟦g⟧ _ rfl) (x.reindex g.ok)).val := by
  rw [natural, natural]
  have h : ⟦f⟧ = ⟦g⟧ := Quotient.sound ⟨e⟩
  exact congrArg (fun i : Hom Δ Γ => M.subTm (interpret r x).val (D.map i)) h

end RSTT.Classifying
