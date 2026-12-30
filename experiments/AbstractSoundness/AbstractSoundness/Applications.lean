import AbstractSoundness.Extension

/-!
# Two checks in arbitrary realizations

The semantic equalities here hold even at target stages outside the
image of the context functor. In the J test the motive has both
ordinary binders. In the point test the entire ordinary telescope may
depend on the compared point.
-/
namespace RSTT.Classifying
open Ordinary Semantics
variable {S : Signature} {T : Theory S} {Γ Δ : Context T}
local notation "⟦" t "⟧" => Quotient.mk inferInstance t
universe o h t s
variable {M : CwF.{o,h,t,s}} {D : Realization (model T) M}

/-- Rebase the judgmental computation rule and then evaluate it at an
arbitrary target substitution. -/
theorem jBeta {A : Ty S Γ.n Γ.m} {a d : Tm S Γ.n Γ.m} {C : Ty S Γ.n (Γ.m+2)}
    (u : IsType Γ.base Γ.tel (.jType A a C))
    (v : HasType Γ.base Γ.tel a A)
    (b : HasType Γ.base Γ.tel d (Ty.atPath C a (.refl a)))
    (r : Name D (⟨_, b.regular.out⟩ : Code Γ))
    (f : Arrow Δ Γ) {W : M.Con} (g : M.Hom W (D.obj Δ)) :
    let E : Code Γ := ⟨_, b.regular.out⟩
    let e := Derivation.jBeta u v b
    let t := Tm.app (.app (.j (Ty.jType A a C) d) a) (.refl a)
    M.subTm (interpret (A := E.pull f) (a := f.tm t) (r.pull ⟦f⟧ _ rfl)
        (e.regular.out.2.1.reindex f.ok)).val g =
      M.subTm (interpret r b).val (M.comp (D.map ⟦f⟧) g) := by
  dsimp only
  rw [natural, sound r _ b (Derivation.jBeta u v b)]
  exact M.subTm_comp _ _ _

namespace Point
variable {n m : Nat} {B : Base T n} {U : Base T (n + 1)}
  {s t : Point S n} {Ξ : Ctx S (n+1) m}

def source (w : WFContext U Ξ) (c : PointComparison B s t U) : Context T :=
  ⟨n, m, B, Ξ.ps (.single s), w.rebase c.left⟩

def target (w : WFContext U Ξ) : Context T := ⟨n+1, m, U, Ξ, w⟩

def left (w : WFContext U Ξ) (c : PointComparison B s t U) : Arrow (source w c) (target w) :=
  ⟨⟨.single s, Tm.var⟩, ⟨c.left, .id (source w c).wf⟩⟩

def right (w : WFContext U Ξ) (c : PointComparison B s t U) : Arrow (source w c) (target w) :=
  ⟨⟨.single t, Tm.var⟩, ⟨c.right, (w.compareCtxWith c).fit⟩⟩

def agree (w : WFContext U Ξ) (c : PointComparison B s t U) :
    (left w c).Agree (right w c) :=
  ⟨.point c, fun i => .refl ((left w c).typing i)⟩

/-- Equality of maps of total contexts after restriction. -/
theorem cancel (D : Realization (model T) M) (w : WFContext U Ξ)
    (c : PointComparison B s t U) :
    D.map ⟦left w c⟧ = D.map ⟦right w c⟧ :=
  congrArg (fun f : Hom (source w c) (target w) => D.map f)
    (Quotient.sound ⟨agree w c⟩)

/-- Applies both to the displayed (2.2) and to system C's additional
pointOn. The hypothesis `c` includes the original ambient faces. -/
theorem compare (w : WFContext U Ξ) (c : PointComparison B s t U)
    (A : Code (target w)) {a : Tm S (n+1) m} (x : HasType U Ξ a A.expr) (r : Name D A) :
    let f := left w c
    let g := right w c
    (interpret (A := A.pull f) (a := f.tm a) (r.pull ⟦f⟧ _ rfl) (x.reindex f.ok)).val =
      (interpret (A := A.pull g) (a := g.tm a) (r.pull ⟦g⟧ _ rfl) (x.reindex g.ok)).val :=
  substitution_congr r x (agree w c)

end Point
end RSTT.Classifying
