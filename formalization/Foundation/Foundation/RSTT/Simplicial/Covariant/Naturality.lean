import Foundation.RSTT.Simplicial.Covariant.Transport

/-! Units, images of lifts and naturality (RS 8.16, 8.17). -/
namespace RSTT.Simplicial.Segal

variable {decls : List (Arity sig)}
open Ordinary

variable {n m : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m}
  {A D E : Ty sig n m} {x y z f g h a b c d u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {p : Point sig (n+1)}
  {l : Nat} {Δ : Ctx sig n l} {σ : TSub sig n m l}
  {Y : Ty sig (n+1) m} {P : Ty sig n (m+1)} {s : Point sig n}

variable {Q : Ty sig n (m+1)} {w : Tm sig n m} {q : Tm sig (n+1) m}

def Along.arrow (d : Along B Γ Y u D) (b : HasType B Γ v D)
    (h : HasType (B.over line) (Γ.ps .weaken) q Y)
    (e : TmEq (B.over lo) (Γ.ps .weaken) q (u.ps .weaken) Y)
    (k : TmEq (B.over hi) (Γ.ps .weaken) q (v.ps .weaken) Y) :
    HasType B Γ (.extLam line q) (overHom Y u v) :=
  let w := d.start.ctx.wf
  (d.both b).intro h (.localEq (genericMember w boundary₁)
    (h.restrict w ⟨.truth⟩) (d.both b).boundary
    (overBranch boundary₁ w (e.trans (d.firstEq b).sym))
    (overBranch boundary₁ w (k.trans (d.lastEq b).sym)))

def overLow (d : Along B Γ Y u D) (b : HasType B Γ v D) (e : HasType B Γ g (overHom Y u v)) :
    TmEq (B.over lo) (Γ.ps .weaken) g.openSection (u.ps .weaken) Y :=
  let w := d.start.ctx.wf
  ((e.openBoundary w).restrict w (.unionLeft lo hi)).trans (d.firstEq b)

def overHigh (d : Along B Γ Y u D) (b : HasType B Γ v D) (e : HasType B Γ g (overHom Y u v)) :
    TmEq (B.over hi) (Γ.ps .weaken) g.openSection (v.ps .weaken) Y :=
  let w := d.start.ctx.wf
  ((e.openBoundary w).restrict w (.unionRight lo hi)).trans (d.lastEq b)

def overIdentity (p : IsType B (Γ.snoc A) P)
    (s : HasType B Γ x A) (a : HasType B Γ u (fiberAt P x)) :
    HasType B Γ (identity u) (overHom (through P (identity x).openSection) u u) := by
  let d := edgeAlong p (idEdge s) a
  let t := s.regular.ctx
  let e := (homData s s).openIntro (s.rebase (.enter t.wf line))
    ((endpoints s s).unique (s.rebase (.enter t.wf boundary₁))
      (.refl (s.rebase (.enter t.wf lo))) (.refl (s.rebase (.enter t.wf hi))))
  exact d.arrow a (.conv (a.rebase (.enter t.wf line)) (.tySym (alongEq p e)))
    (.refl d.start.boundary) (.refl (d.last a))

def Covariant.unit (c : Covariant B Γ A P) (s : HasType B Γ x A)
    (a : HasType B Γ u (fiberAt P x)) :
    Path B Γ (fiberAt P x) (action c.proof.term (identity x) u) u :=
  c.classify (idEdge s) a a (overIdentity c.family s a)

def sectionOver (p : IsType B (Γ.snoc A) P) (r : Edge B Γ A x y f)
    (s : HasType B Γ g (.pi A P)) :
    HasType B Γ (.extLam line (.app (g.ps .weaken) f.openSection))
      (overHom (through P f.openSection) (g.app x) (g.app y)) := by
  let w := s.regular.ctx.wf
  let d := edgeAlong p r (.app s r.src)
  apply d.arrow (.app s r.tgt)
  · exact .app (s.rebase (.enter w line)) r.arrow.openSection
  · exact (Derivation.refl (s.rebase (.enter w lo))).appCongr (edgeLow r)
  · exact (Derivation.refl (s.rebase (.enter w hi))).appCongr (edgeHigh r)

def Covariant.sectionPath (c : Covariant B Γ A P) (r : Edge B Γ A x y f)
    (s : HasType B Γ g (.pi A P)) :
    Path B Γ (fiberAt P y) (action c.proof.term f (g.app x)) (g.app y) :=
  c.classify r (.app s r.src) (.app s r.tgt) (sectionOver c.family r s)

def fiberMap (A : Ty sig n m) (P Q : Ty sig n (m+1)) := Ty.pi A (P.arrow Q)

theorem fiberMap_sub (A : Ty sig n m) (P Q : Ty sig n (m+1)) (σ : TSub sig n m l) :
    (fiberMap A P Q).sub σ = fiberMap (A.sub σ) (P.sub (TSub.lift σ)) (Q.sub (TSub.lift σ)) := by
  rw [fiberMap, Ty.sub, Ty.arrow_sub]
  rfl

def fiberComponent (t : HasType B Γ h (fiberMap A P Q)) (s : HasType B Γ x A) :
    HasType B Γ (h.app x) ((fiberAt P x).arrow (fiberAt Q x)) := by
  have e := Derivation.app t s
  rw [Ty.arrow_sub] at e
  exact e

def fiberComponentEq (t : HasType B Γ h (fiberMap A P Q))
    (e : TmEq B Γ x y A) (k : TmEq B Γ u v (fiberAt P x)) :
    TmEq B Γ ((h.app x).app u) ((h.app y).app v) (fiberAt Q x) := by
  have r := (Derivation.refl t).appCongr e
  rw [Ty.arrow_sub] at r
  have s := r.appCongr k
  rw [Ty.drop_inst] at s
  exact s

theorem fiberMap_ps {j : Nat} (A : Ty sig n m) (P Q : Ty sig n (m+1)) (ρ : PSub sig n j) :
    (fiberMap A P Q).ps ρ = fiberMap (A.ps ρ) (P.ps ρ) (Q.ps ρ) := by
  simp only [fiberMap, Ty.ps, Ty.arrow, Ty.mixed]
  rfl

def fiberComponentAt (t : HasType B Γ h (fiberMap A P Q)) (K : Shape I) :
    HasType (B.over K) (Γ.ps .weaken) (h.ps .weaken)
      (fiberMap (A.ps .weaken) (P.ps .weaken) (Q.ps .weaken)) := by
  rw [← fiberMap_ps]
  exact t.rebase (.enter t.regular.ctx.wf K)

def mapOver (q₀ : IsType B (Γ.snoc A) Q) (t : HasType B Γ h (fiberMap A P Q)) (r : Edge B Γ A x y f)
    (a : HasType B Γ u (fiberAt P x)) (b : HasType B Γ v (fiberAt P y))
    (e : HasType B Γ g (overHom (through P f.openSection) u v)) :
    HasType B Γ (.extLam line (.app (.app (h.ps .weaken) f.openSection) g.openSection))
      (overHom (through Q f.openSection) ((h.app x).app u) ((h.app y).app v)) :=
  let p := t.regular.out.openPi.2.openPi.1
  let d := edgeAlong p r a
  let c := edgeAlong q₀ r ((fiberComponent t r.src).applyArrow a)
  c.arrow ((fiberComponent t r.tgt).applyArrow b)
    ((fiberComponent (fiberComponentAt t line) r.arrow.openSection).applyArrow e.openSection)
    (fiberComponentEq (fiberComponentAt t lo) (edgeLow r) (overLow d b e))
    (fiberComponentEq (fiberComponentAt t hi) (edgeHigh r) (overHigh d b e))

def Covariant.natural (c : Covariant B Γ A P) (d : Covariant B Γ A Q)
    (t : HasType B Γ h (fiberMap A P Q)) (r : Edge B Γ A x y f)
    (a : HasType B Γ u (fiberAt P x)) :
    Path B Γ (fiberAt Q y) ((h.app y).app (action c.proof.term f u))
      (action d.proof.term f ((h.app x).app u)) :=
  (d.classify r ((fiberComponent t r.src).applyArrow a) ((fiberComponent t r.tgt).applyArrow (c.act r a))
    (mapOver d.family t r a (c.act r a) (c.trans r a))).reverse

end RSTT.Simplicial.Segal
