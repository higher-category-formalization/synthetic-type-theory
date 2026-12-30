import Replay.Reduction

/-!
# Three equivalent schemas of admissibility in the displayed calculus A

Each function returns A proof trees from the assumed transformer.
The equivalences concern existence of these transformers.
-/
namespace RSTT.Displayed

variable {S : Signature} {T : Theory S} {I : Cube S} {ψ : Shape I}

def Generic.onShape (h : Generic T ψ) : On T ψ := h.one.onShape
def One.generic (h : One T ψ) : Generic T ψ := h.onShape.generic
def On.one (h : On T ψ) : One T ψ := h.generic.one

theorem on_iff_one : Nonempty (On T ψ) ↔ Nonempty (One T ψ) :=
  ⟨fun ⟨h⟩ => ⟨h.one⟩, fun ⟨h⟩ => ⟨h.onShape⟩⟩

theorem one_iff_generic : Nonempty (One T ψ) ↔ Nonempty (Generic T ψ) :=
  ⟨fun ⟨h⟩ => ⟨h.generic⟩, fun ⟨h⟩ => ⟨h.one⟩⟩

theorem on_iff_generic : Nonempty (On T ψ) ↔ Nonempty (Generic T ψ) :=
  ⟨fun ⟨h⟩ => ⟨h.generic⟩, fun ⟨h⟩ => ⟨h.onShape⟩⟩

/-- G implies fiber conversion under any dependent ordinary telescope.
Only the schema for the original shape ψ is used, even under other shape binders. -/
def Generic.compareType (g : Generic T ψ) {n m : Nat} {B : Base T n} {s t : Point S n}
    {Γ : Ctx S (n+1) m} {F : Ty S (n+1) m}
    (hs : Typed B.cube s I) (ht : Typed B.cube t I)
    (p : Holds B (ψ.atPoint s)) (q : Holds B (ψ.atPoint t)) (e : Holds B (.eq s t))
    (d : IsType (B.over ψ) Γ F) :
    TyEq B (Γ.ps (.single s)) (F.ps (.single s)) (F.ps (.single t)) :=
  let r : Comparison B ψ s t := ⟨g.one, hs, ht, p, q, e⟩
  r.fiber d (r.telescope d.regular.ctx)

theorem all_iff_generic :
    Nonempty (∀ {J : Cube S} (χ : Shape J), On T χ) ↔
    Nonempty (∀ {J : Cube S} (χ : Shape J), Generic T χ) :=
  ⟨fun ⟨h⟩ => ⟨fun χ => (h χ).generic⟩, fun ⟨h⟩ => ⟨fun χ => (h χ).onShape⟩⟩

end RSTT.Displayed
