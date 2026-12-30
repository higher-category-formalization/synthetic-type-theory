import Foundation.RSTT.Simplicial.Covariant.DependentFilling
import Foundation.RSTT.Ordinary.Derived.Identity.BasedCriterion

/-!
# Segal condition on the total type (RS 8.8)

Theorem 4.3 splits each strict filler of the total horn into a base
filler and a dependent filler over it. Contract each part separately,
retaining the exact boundary data at the generic base filler.
-/
namespace RSTT.Simplicial.Segal.DependentTriangle

variable {decls : List (Arity sig)}
open Ordinary TriangleRetract

variable {n m l : Nat} {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {P : Ty sig n (m+1)} {x y u v f g : Tm sig n m}
  {a b q : Tm sig (n+1) m} {σ : TSub sig n m l}
  {s t : Point sig n}

/-- Contract a dependent sum by transporting the chosen fiber center
along the contraction of the base. -/
def sigmaContr (s : Contr B Γ A) (t : Contr B (Γ.snoc A) P) :
    Contr B Γ (.sigma A P) := by
  let a := s.center.regular.out
  let p := t.center.regular.out
  let r := Derivation.sigmaF a p
  have u := t.inst s.center
  rw [Ty.isContr_sub] at u
  refine contract (.pair a p s.center u.center) ?_
  have z := r.newest
  rw [Ty.sub] at z
  let v := Derivation.fst z
  let h := z.regular.out.openSigma.2
  have q := u.center.wk r
  rw [Judgment.sub,Ty.inst_sub] at q
  let k := (s.weakenContr r).line v
  let first := Total.pairPath h k.typed q
  have T := t.subst ((TypedSubst.shift r.extend).lift v.regular.out.extend (.tyRefl v.regular.out))
  rw [Ty.isContr_sub] at T
  have e := T.inst v
  rw [Ty.isContr_sub] at e
  let second := Total.fixedPair h v (e.join (h.transport k.typed q) (.snd z))
  exact first.concat (second.concat (Derivation.sigmaEta z).sym.toPath)

def pairData (p : IsType B (Γ.snoc A) P)
    (h : HasType (B.over horn₂₁) (Γ.ps .weaken) q ((Ty.sigma A P).ps .weaken)) :
    PairExtension B Γ horn₂₁ triangle (A.ps .weaken) (P.ps .weaken) q.fst q.snd :=
  let w := p.regular.ctx.openCtx.1
  ⟨⟨horn₂₁InSimplex,w,p.regular.ctx.openCtx.2.rebase (.enter w.wf triangle),.fst h⟩,
    p.rebase (.enter w.wf triangle), .snd h⟩

def fiberContr (c : Covariant B Γ A P)
    (d : PairExtension B Γ horn₂₁ triangle (A.ps .weaken) (P.ps .weaken) a b)
    (ax : Relative.Funext B Γ hi line) :
    Contr B (Γ.snoc (.ext horn₂₁ triangle (A.ps .weaken) a))
      (.sectionFiber horn₂₁ triangle (P.ps .weaken) b) := by
  let E := d.form
  let k := d.weaken E.extend
  let u := E.newest
  have t := u.openSection
  have bdy := (k.secondData u).boundary
  let i : Relative.Funext B (Γ.snoc (.ext horn₂₁ triangle (A.ps .weaken) a)) hi line :=
    ⟨fun i z => ax.atFamily (aboveTrans (.next .here) i) z⟩
  have r := overTriangle (c.wk E) (q := (Tm.var 0).openSection) (b := b.sub TSub.shift)
    (by rw [Ty.mixed]; exact t)
    (by rw [through, Ty.mixed _ (TSub.lift _), TSub.ps_lift]; exact bdy) i
  rw [through, Ty.mixed _ (TSub.lift _), TSub.ps_lift] at r
  exact r

def totalContr (c : Covariant B Γ A P) (s : Witness B Γ (isSegal A))
    (h : HasType (B.over horn₂₁) (Γ.ps .weaken) q ((Ty.sigma A P).ps .weaken))
    (ax : Relative.Funext B Γ hi line) :
    Contr B Γ (.ext horn₂₁ triangle ((Ty.sigma A P).ps .weaken) q) :=
  let d := pairData c.family h
  let k := sigmaContr (openFilling s d.boundary) (fiberContr c d ax)
  let r := JudgmentalRetract.mk d.iso.forward d.iso.backward d.iso.left
  (r.contract k).convertContr (.extEq horn₂₁InSimplex d.ctx (.tyRefl d.leftData.family)
    (.sym (.sigmaEta h)))

/-- The only extensionality input is the provider at the final vertex. -/
def segal (c : Covariant B Γ A P) (s : Witness B Γ (isSegal A))
    (ax : Relative.Funext B Γ hi line) : Witness B Γ (isSegal (.sigma A P)) := by
  let t := Derivation.sigmaF c.family.regular.ctx.openCtx.2 c.family
  let d := Diagram.form horn₂₁ t
  have v := d.newest
  rw [Ty.diagram_sub,Ty.sub] at v
  have k := s.wk d
  rw [isSegal_sub] at k
  apply fromGeneric t
  exact totalContr (c.wk d) k v.openSection
    ⟨fun i z => ax.atFamily (aboveTrans (.next .here) i) z⟩

end RSTT.Simplicial.Segal.DependentTriangle
