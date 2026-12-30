import Foundation.RSTT.Ordinary.Derived.Identity.Based
import Foundation.RSTT.Ordinary.Derived.Extension.Pairs

/-!
# RS v5, Axiom 4.6 and Proposition 4.10

Each use of relative function extensionality takes an object-language
witness for a single family and prescribed boundary. It can be an ordinary
variable. Neither its existence nor ordinary funext is a rule of the core.
-/
namespace RSTT.Ordinary

variable {S : Signature} {T : Language S} {n m l : Nat}
  {B : Base T n} {Γ : Ctx S n m} {I : Cube S} {φ ψ : Shape I}
  {X : Ty S (n+1) m} {a b e : Tm S (n+1) m} {f g p : Tm S n m}

/-- A single instance of 4.6. The domain is the type of sections of the
family of contractions over the large shape, with empty boundary. -/
def Ty.relativeFunext (φ ψ : Shape I) (X : Ty S (n+1) m) (a : Tm S (n+1) m) : Ty S n m :=
  .arrow (.shapePi ψ X.isContr) (Ty.ext φ ψ X a).isContr

def ExtensionData.relativeFunext (h : ExtensionData B Γ φ ψ X a) :
    IsType B Γ (.relativeFunext φ ψ X a) :=
  (emptyData h.ctx h.family.isContr).form.arr h.form.isContr

theorem Ty.relativeFunext_sub (φ ψ : Shape I) (X : Ty S (n+1) m)
    (a : Tm S (n+1) m) (σ : TSub S n m l) :
    (relativeFunext φ ψ X a).sub σ =
    relativeFunext φ ψ (X.sub (TSub.ps .weaken σ)) (a.sub (TSub.ps .weaken σ)) := by
  rw [relativeFunext, arrow_sub, isContr_sub, shapePi, sub, sub, isContr_sub]
  rfl

def ExtensionData.contract (h : ExtensionData B Γ φ ψ X a)
    (ax : Witness B Γ (.relativeFunext φ ψ X a))
    (c : Contr (B.over ψ) (Γ.ps .weaken) X) : Contr B Γ (.ext φ ψ X a) :=
  (ax.typed.applyArrow (Derivation.shapeLam h.ctx c.typed)).witness

namespace HomotopyExtension

/-- The family of pairs (y, y = b) with prescribed pair (a,e). -/
def data (h : ExtensionData B Γ φ ψ X a)
    (v : HasType (B.over ψ) (Γ.ps .weaken) b X)
    (q : HasType (B.over φ) (Γ.ps .weaken) e (.path X a b)) :
    PairExtension B Γ φ ψ X (X.toPoint b) a e :=
  ⟨h, v.toPoint, by rw [Ty.toPoint_inst]; exact q⟩

/-- RS 4.10 as a single dependent pair. -/
def pair (h : ExtensionData B Γ φ ψ X a)
    (v : HasType (B.over ψ) (Γ.ps .weaken) b X)
    (q : HasType (B.over φ) (Γ.ps .weaken) e (.path X a b))
    (ax : Witness B Γ (.relativeFunext φ ψ (PathEnd.right.space X b) (.pair a e))) :
    Witness B Γ (.sigmaExt φ ψ X (X.toPoint b) a e) :=
  let k := data h v q
  let u := k.leftData.contract ax (PathEnd.right.contractible v)
  (k.iso.forward.applyArrow u.center).witness

/-- Both prescribed restrictions are strict, including the restriction
of the homotopy to e. The large-shape section b is given as an open term. -/
def extend (h : ExtensionData B Γ φ ψ X a)
    (v : HasType (B.over ψ) (Γ.ps .weaken) b X)
    (q : HasType (B.over φ) (Γ.ps .weaken) e (.path X a b))
    (ax : Witness B Γ (.relativeFunext φ ψ (PathEnd.right.space X b) (.pair a e))) :
    Σ y : Witness B Γ (.ext φ ψ X a),
      Witness B Γ (.ext φ ψ (.path X y.term.openSection b) e) := by
  let w := pair h v q ax
  refine ⟨⟨w.term.fst, .fst w.typed⟩, ?_⟩
  have z := w.typed.sndSection
  rw [Ty.toPoint_inst] at z
  exact z.witness

end HomotopyExtension

end RSTT.Ordinary
