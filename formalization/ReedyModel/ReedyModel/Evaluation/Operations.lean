import ReedyModel.Evaluation.AtStage
import ReedyModel.Evaluation.Sections

/-!
# The binder and pair operations on readings

An ordinary binder is opened at the generic variable of the
comprehension. A point binder is opened on the full outer shape.
The three η rules follow from the inverse laws of the split operations.
-/
namespace RSTT.Simplicial.Split.Geometry.Graph
open Ordinary Descent Classifying Transfer Transfer.Double Families
noncomputable section
universe u
variable {R : Evaluation.{u}} (h : Graph R)
  {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
  {A : Ty sig n m} {P : Ty sig n (m+1)} {f : Tm sig n m}

structure Products (R : Evaluation.{u}) : Prop where
  abs : ∀ {n m} {B : Base theory.bare n} {X : Double.{u}} {e : Assignment B m X}
    {T : TypeOver X} {Z : TypeOver T.total} {d s},
    R (e.extend T) d Z s → R e (.lam d) (TypeOver.pi T Z) (Split.lam s)
  atVar : ∀ {n m} {B : Base theory.bare n} {X : Double.{u}} {e : Assignment B m X}
    {T : TypeOver X} {Z : TypeOver T.total} {f s},
    R e f (TypeOver.pi T Z) s → R (e.extend T) f.expand Z (applyAt Z.name s)
  pair : ∀ {n m} {B : Base theory.bare n} {X : Double.{u}} {e : Assignment B m X}
    {T : TypeOver X} {Z : TypeOver T.total} {x y s t},
    R e x T s → R e y (Z.pull (graph s)) t →
    R e (.pair x y) (TypeOver.sigma T Z) (Split.tuple s t)
  components : ∀ {n m} {B : Base theory.bare n} {X : Double.{u}} {e : Assignment B m X}
    {T : TypeOver X} {Z : TypeOver T.total} {z s},
    R e z (TypeOver.sigma T Z) s → R e (.fst z) T (first (b := Z.name) s) ∧
    R e (.snd z) (Z.pull (graph (first (b := Z.name) s))) (second (b := Z.name) s)

theorem piEta (p : Products R) :
    h.reader.coords.TermEq B Γ f (.lam f.expand) (.pi A P) := by
  apply h.termEq
  intro X e T s _ d r
  cases d with
  | pi _ _ =>
    have t := p.abs (p.atVar r)
    erw [Split.piEta] at t
    exact t

theorem sigmaEta (p : Products R) :
    h.reader.coords.TermEq B Γ f (.pair (.fst f) (.snd f)) (.sigma A P) := by
  apply h.termEq
  intro X e T s _ d r
  cases d with
  | sigma _ _ =>
    have t := p.pair (p.components r).1 (p.components r).2
    erw [sumEta] at t
    exact t

theorem lamEq (p : Products R) {b c : Tm sig n (m+1)}
    (u : IsType B Γ A) (v : TmEq B (Γ.snoc A) b c P)
    (j : h.reader.coords.TermEq B (Γ.snoc A) b c P) :
    h.reader.coords.TermEq B Γ (.lam b) (.lam c) (.pi A P) := by
  apply h.termEq
  intro X e T s w d r
  cases d with
  | pi a t =>
    have z := h.snoc u.regular.ctx.wf w a
    obtain ⟨_,k⟩ := h.total z v.regular.out.2.1 t
    cases h.unique (Named.pi a t).presented (p.abs k) r
    exact p.abs (h.changeTerm z j v.regular.out.2.1 v.regular.out.2.2 t k)

variable {I : Cube sig} {φ ψ : Shape I} {D : Ty sig (n+1) m} {a : Tm sig (n+1) m}

theorem extEta (p : Extensions R) :
    h.reader.coords.TermEq B Γ f (.extLam ψ f.openSection) (.ext φ ψ D a) := by
  apply h.termEq
  intro X e T s _ d r
  cases d with
  | ext i t u =>
    have q := p.close (e := e) i _ (p.openAt i r)
    erw [Extension.eta] at q
    exact q

theorem extLamEq (p : Extensions R) {b c : Tm sig (n+1) m}
    (w : WFContext B Γ)
    (v : TmEq (B.over ψ) (Γ.ps .weaken) b c D)
    (u : TmEq (B.over φ) (Γ.ps .weaken) b a D)
    (j : h.reader.coords.TermEq (B.over ψ) (Γ.ps .weaken) b c D)
    (l : h.reader.coords.TermEq (B.over φ) (Γ.ps .weaken) b a D) :
    h.reader.coords.TermEq B Γ (.extLam ψ b) (.extLam ψ c) (.ext φ ψ D a) := by
  apply h.termEq
  intro X e T s m' d r
  cases d with
  | @ext _ _ _ _ _ _ _ _ _ _ Z i y t u' =>
    have z := h.over w.wf m' ψ
    obtain ⟨x,k⟩ := h.total z v.regular.out.2.1 t
    have q := h.sub (h.restrict w.wf i) k
    erw [Tm.ps_id,Tm.sub_id] at q
    have g := h.changeTerm (h.over w.wf m' φ) l u.regular.out.2.1 u.regular.out.2.2
      (h.boundary w.wf i t) q
    let body : Body i Z y := ⟨x,h.unique (t.presented.pull _) g u'⟩
    cases h.unique (Named.ext i t u').presented (p.close i body k) r
    exact p.close i body (h.changeTerm z j v.regular.out.2.1 v.regular.out.2.2 t k)

end
end RSTT.Simplicial.Split.Geometry.Graph
