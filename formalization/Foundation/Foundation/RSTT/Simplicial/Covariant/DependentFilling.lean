import Foundation.RSTT.Simplicial.Covariant.DependentRetract

/-!
# Dependent horn filling (RS 8.8, 8.11)

First solve the square problem by contracting each vertical line,
including its prescribed initial value. Relative function extensionality
is required only for the outer shape extension at the final vertex.
The triangle follows by the dependent retraction.
-/
namespace RSTT.Simplicial.Segal.DependentTriangle

variable {decls : List (Arity sig)}
open Ordinary TriangleRetract

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {P : Ty sig n (m+1)} {x y u v f g : Tm sig n m}
  {a b q : Tm sig (n+1) m} {σ : TSub sig n m l}
  {s t : Point sig n}

def lineContr (c : Covariant B Γ A P)
    (h : HasType (B.over line) (Γ.ps .weaken) q (A.ps .weaken))
    (u : HasType (B.over lo) (Γ.ps .weaken) b (through P q)) :
    Contr B Γ (.ext lo line (through P q) b) := by
  let w := c.proof.typed.regular.ctx
  let v := h.restrict w.wf (show Shape.Inclusion theory lo line from ⟨.truth⟩)
  have a := u.atMember typedZero ⟨w.wf,.refl typedZero⟩
  rw [Judgment.ps, through, Ty.mixed, TSub.ps_one, Ty.ps_comp, PSub.weaken_single, Ty.ps_id] at a
  let r := c.liftBody h (atInitial w v) a
  exact r.convertContr (.extEq ⟨.truth⟩ w (.tyRefl r.center.regular.out.openExt.family)
    (atInitial w u).sym)

abbrev order := ProductOrder.direct (U := interval) (V := interval)

theorem pairThrough (P : Ty sig n (m+1)) (q : Tm sig (n+1) m) :
    (through P q).ps order.pairSub = through (P.ps .weaken) (q.ps order.pairSub) := by
  simp only [through, Ty.mixed, TSub.ps_one, Ty.ps_comp]
  rfl

def squareContr (c : Covariant B Γ A P)
    (h : HasType (B.over square) (Γ.ps .weaken) q (A.ps .weaken))
    (d : ExtensionData B Γ horn₂₁ square (through P q) b)
    (ax : Relative.Funext B Γ hi line) :
    Contr B Γ (.ext horn₂₁ square (through P q) b) := by
  let j := Corner.product d
  have t := ProductExtension.pair (o := order) (θ := line) (ν := line) h d.ctx.wf
  have k : (A.ps .weaken).ps order.pairSub = (A.ps .weaken).ps .weaken := by
    rw [Ty.ps_comp, Ty.ps_comp]; rfl
  rw [Judgment.ps, k] at t
  refine (JudgmentalRetract.mk j.iso.forward j.iso.backward j.iso.left).contract
    (j.outerData.contract (ax.atFamily .here j.outerData) ?_)
  have u := j.innerData.boundary
  rw [pairThrough] at u
  simp only [ProductExtension.innerTy, pairThrough]
  exact lineContr (c.enter line) t u

def ofDiagram (c : Covariant B Γ A P)
    (h : HasType B Γ g (.diagram triangle A))
    (bdy : HasType (B.over horn₂₁) (Γ.ps .weaken) b (through P g.openSection))
    (ax : Relative.Funext B Γ hi line) :
    Contr B Γ (.ext horn₂₁ triangle (through P g.openSection) b) :=
  (retract c.family h bdy).contract (squareContr c (spreadTyped h) (wide c.family h bdy) ax)

/-- A fixed base triangle and a dependent section on the prescribed horn.
No Segal hypothesis on the base enters this step. -/
def overTriangle (c : Covariant B Γ A P)
    (h : HasType (B.over triangle) (Γ.ps .weaken) q (A.ps .weaken))
    (bdy : HasType (B.over horn₂₁) (Γ.ps .weaken) b (through P q))
    (ax : Relative.Funext B Γ hi line) :
    Contr B Γ (.ext horn₂₁ triangle (through P q) b) := by
  let w := c.proof.typed.regular.ctx
  let t := Derivation.shapeLam w h
  let e := (c.family.rebase (.enter w.wf triangle)).fiberEq (Diagram.openBeta w h)
  let u := Derivation.conv bdy (.tySym (e.restrict w.wf horn₂₁InSimplex))
  exact (ofDiagram c t u ax).convertContr (.extEq horn₂₁InSimplex w e (.refl u))

end RSTT.Simplicial.Segal.DependentTriangle
