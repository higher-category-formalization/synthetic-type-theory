import Semantics.Typed
import Semantics.PointOn

/-!
# From the raw tree interpretation to typed set fibers

A fiber of an actual extension type is isomorphic to the type of
dependent sections satisfying its strict boundary. Discrete paths are
also computed as typed fibers. This tests the hypotheses of Axiom 4.6
on every supported extension formation judgment.
-/
namespace RSTT.Semantics.Relative

open Ordinary Interpretation Restricted _root_.RSTT.Semantics.Typed _root_.Semantics.Universes
noncomputable section

universe u v
variable {S : Signature} {T : Theory S} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m : Nat} {I : Cube S} {φ ψ : Shape I}
  {B : Base T n} {Γ : Ctx S n m} {ρ : M.Env n} {γ : Store M G m}

/-- The interpreted type as a Lean type, retaining membership evidence. -/
abbrev Fiber (ρ : M.Env n) (γ : Store M G m) (A : Ty S n m) := {v // member ρ γ A v}

theorem fiber_ps {k : Nat} (ρ : M.Env k) (γ : Store M G m) (σ : PSub S n k)
    (A : Ty S n m) :
    Fiber ρ γ (A.ps σ) = Fiber (M.pull ρ σ) γ A :=
  congrArg Subtype (funext (member_ps ρ σ γ A))

theorem fiber_sub {l : Nat} (ρ : M.Env n) (γ : Store M G l) (σ : TSub S n m l)
    (A : Ty S n m) :
    Fiber ρ γ (A.sub σ) = Fiber ρ (pullTerms ρ γ σ) A :=
  congrArg Subtype (funext (member_sub ρ γ σ A))

def element {a : Tm S n m} {A : Ty S n m}
    (h : member ρ γ A (term ρ γ a)) : Fiber ρ γ A := ⟨_, h⟩

def interpret (ok : M.Models T) {a : Tm S n m} {A : Ty S n m}
    (d : HasType B Γ a A) (hd : Supported d) (w : Valid B Γ ρ γ) : Fiber ρ γ A :=
  element (a := a) (sound ok d hd w)

/-- Only membership proofs depend on a choice of supported derivation. -/
theorem independent (ok : M.Models T) {a : Tm S n m} {A : Ty S n m}
    (d d' : HasType B Γ a A) (hd : Supported d) (hd' : Supported d')
    (w : Valid B Γ ρ γ) :
    interpret ok d hd w = interpret ok d' hd' w := rfl

theorem transport_val {P Q : Value M G → Prop} (e : P = Q) (x : Subtype P) :
    (cast (congrArg Subtype e) x).val = x.val := by cases e; rfl

theorem element_ps {k : Nat} {ρ : M.Env k} {σ : PSub S n k} {A : Ty S n m}
    {a : Tm S n m}
    (h : member ρ γ (A.ps σ) (term ρ γ (a.ps σ)))
    (h' : member (M.pull ρ σ) γ A (term (M.pull ρ σ) γ a)) :
    cast (fiber_ps ρ γ σ A) (element h) = element h' := by
  apply Subtype.ext
  exact (transport_val (funext (member_ps ρ σ γ A)) (element h)).trans (term_ps ρ σ γ a)

theorem element_sub {l : Nat} {γ : Store M G l} {σ : TSub S n m l} {A : Ty S n m}
    {a : Tm S n m}
    (h : member ρ γ (A.sub σ) (term ρ γ (a.sub σ)))
    (h' : member ρ (pullTerms ρ γ σ) A (term ρ (pullTerms ρ γ σ) a)) :
    cast (fiber_sub ρ γ σ A) (element h) = element h' := by
  apply Subtype.ext
  exact (transport_val (funext (member_sub ρ γ σ A)) (element h)).trans (term_sub ρ γ σ a)

def pathIso {a b : Tm S n m} {A : Ty S n m}
    (x : member ρ γ A (term ρ γ a)) (y : member ρ γ A (term ρ γ b)) :
    Iso (Fiber ρ γ (.path A a b)) (Path (element x) (element y)) where
  toFun p := Path.intro (Subtype.ext p.property.2.1)
  invFun q := ⟨_, x, congrArg (fun z : Fiber ρ γ A => z.val) q.eq, rfl⟩
  left p := Subtype.ext p.property.2.2.symm
  right _ := Path.unique ..

namespace Boundary

variable {A : Ty S (n+1) m} {a : Tm S (n+1) m}
  (w : Formed ρ γ (.ext φ ψ A a))

def includeFace (x : Domain M φ) : Domain M ψ := ⟨x.val, w.1 _ x.property⟩

def family (ρ : M.Env n) (γ : Store M G m) (ψ : Shape I) (A : Ty S (n+1) m)
    (x : Domain M ψ) := Fiber (push ρ x.val) γ A

def prescribed (x : Domain M φ) : family ρ γ ψ A (includeFace w x) :=
  ⟨term (push ρ x.val) γ a, w.2.2 _ x.property⟩

abbrev Sections := Extension (includeFace w) (family ρ γ ψ A) (prescribed w)

def decode (v : Fiber ρ γ (.ext φ ψ A a)) : Sections w :=
  ⟨fun x => ⟨v.val.atPoint x.val, v.property.2.1 _ x.property⟩,
    fun x => Subtype.ext (v.property.2.2 _ x.property).2⟩

def encode (f : Sections w) : Fiber ρ γ (.ext φ ψ A a) := by
  refine ⟨.sectionVal ψ (fun x h => (f.val ⟨x,h⟩).val), ?_, ?_, ?_⟩
  · congr 1
    funext x hx
    rw [section_beta hx]
  · intro x hx
    rw [section_beta hx]
    exact (f.val ⟨x,hx⟩).property
  · intro x hx
    have hy := w.1 x hx
    rw [section_beta hy]
    exact ⟨hy, congrArg Subtype.val (f.property ⟨x,hx⟩)⟩

def sectionIso : Iso (Sections w) (Fiber ρ γ (.ext φ ψ A a)) where
  toFun := encode w
  invFun := decode w
  left f := by
    apply Subtype.ext
    funext x
    exact Subtype.ext (section_beta x.property (fun y h => (f.val ⟨y,h⟩).val))
  right f := Subtype.ext f.property.1.symm

/-- Relative extensionality as a data-producing operation in this
interpretation. A family of centers and contractions is an input. -/
def relative46 (c : ∀ x, Contr (family ρ γ ψ A x)) : Contr (Fiber ρ γ (.ext φ ψ A a)) :=
  Contr.along (sectionIso w) (relative (includeFace w) (prescribed w) c)

def ofFormation (ok : M.Models T)
    (d : IsType B Γ (.ext φ ψ A a)) (hd : Supported d) (h : Valid B Γ ρ γ)
    (c : ∀ x, Contr (family ρ γ ψ A x)) :
    Contr (Fiber ρ γ (.ext φ ψ A a)) :=
  relative46 (φ := φ) (ψ := ψ) (a := a) (sound ok d hd h) c

end Boundary
end
end RSTT.Semantics.Relative
