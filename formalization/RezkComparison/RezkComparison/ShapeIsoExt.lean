import RezkComparison.ShapeIsoFields

/-! RS 10.4 over a shape. The round trips compare generic fields by judgmental equality. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D E : Ty sig n m} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {s : Point sig n}

set_option maxRecDepth 4096
set_option maxHeartbeats 750000

namespace Shapes

section
variable (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (.diagram K D)) (G : HasType B Γ g (.diagram K D))
include C U F G

def presentIso (z : HasType B Γ u (isos (.diagram K D) c f g)) :
    Σ v : Witness B Γ (pointIso K D d f g), Match B Γ K D f g u v.term := by
  let t := F.regular.ctx
  let a := isoArrow F G z
  let q := (pointForward C U a (isoData z)).typed.openSection
  let r := introIso (overSegal K U) (generic a) q
  exact ⟨(Derivation.shapeLam t r).witness,
    (introIsoBeta (overSegal K U) (generic a) q).sym.trans (.fstEq (r.openShapeBeta t).sym)⟩

def collectIso (w : Relative.Funext B Γ (.empty I) K) (z : HasType B Γ v (pointIso K D d f g)) :
    Σ u : Witness B Γ (isos (.diagram K D) c f g), Match B Γ K D f g u.term v := by
  let t := F.regular.ctx
  let p := Derivation.fst z.openSection
  let a := assemble F G p
  let r := assembleBeta F G p
  let k := pointBackward w C U a (.shapeLam t (retargetBi z.openSection r.sym))
  let y := introIso C a k.typed
  exact ⟨y.witness,(compCongr (isoArrow F G y) a (introIsoBeta C a k.typed)).trans r⟩

def giveIso :
    Σ i : Witness B Γ ((isos (.diagram K D) c f g).arrow (pointIso K D d f g)),
      Match B (Γ.snoc (isos (.diagram K D) c f g)) K (D.sub TSub.shift)
        (f.sub TSub.shift) (g.sub TSub.shift) (.var 0) i.term.expand := by
  let L := isosForm C F G
  have h := L.newest
  rw [isos_sub,Ty.diagram_sub] at h
  let k := presentIso (diagramSegal C L) (weakSegal U L) (wkDiagram F L) (wkDiagram G L) h
  have r : HasType B (Γ.snoc (isos (.diagram K D) c f g)) k.1.term ((pointIso K D d f g).sub TSub.shift) := by
    rw [pointIso_sub]
    exact k.1.typed
  refine ⟨(Derivation.lam L r).witness,?_⟩
  have e := r.expandLam
  rw [pointIso_sub] at e
  exact k.2.trans (.fstEq e.sym.openEq)

def takeIso (w : Relative.Funext B Γ (.empty I) K) :
    Σ i : Witness B Γ ((pointIso K D d f g).arrow (isos (.diagram K D) c f g)),
      Match B (Γ.snoc (pointIso K D d f g)) K (D.sub TSub.shift)
        (f.sub TSub.shift) (g.sub TSub.shift) i.term.expand (.var 0) := by
  let R := pointIsoForm U F G
  have h := R.newest
  rw [pointIso_sub] at h
  let k := collectIso (diagramSegal C R) (weakSegal U R) (wkDiagram F R) (wkDiagram G R) (weak w R) h
  have r : HasType B (Γ.snoc (pointIso K D d f g)) k.1.term ((isos (.diagram K D) c f g).sub TSub.shift) := by
    rw [isos_sub,Ty.diagram_sub]
    exact k.1.typed
  refine ⟨(Derivation.lam R r).witness,?_⟩
  have e := r.expandLam
  rw [isos_sub,Ty.diagram_sub] at e
  let p := wkDiagram F R
  let q := wkDiagram G R
  exact (compCongr (isoArrow p q e.regular.out.2.1) (isoArrow p q k.1.typed) (.fstEq e)).trans k.2

end

def matchApply {L : Ty sig n m} {u v a : Tm sig n (m+1)} (_l : IsType B Γ L)
    (h : Match B (Γ.snoc L) K (D.sub TSub.shift)
        (f.sub TSub.shift) (g.sub TSub.shift) u v)
    (t : IsType B Γ E) (z : HasType B (Γ.snoc E) a (L.sub TSub.shift)) :
    Match B (Γ.snoc E) K (D.sub TSub.shift)
      (f.sub TSub.shift) (g.sub TSub.shift)
      (u.sub (TSub.snoc TSub.shift a)) (v.sub (TSub.snoc TSub.shift a)) := by
  have k := matchSub h ((TypedSubst.shift t.extend).snoc z)
  simp only [Ty.sub_comp,Tm.sub_comp,TSub.shift_snoc] at k
  exact k

/-- RS 10.4. The comparison at the generic variable is the component
of the underlying transformation. Its inverse uses component assembly. -/
def theorem104 (w : WeakFunext B Γ) (ax : Relative.Funext B Γ (.empty I) K)
    (o : WeakFunext (B.over K) (Γ.ps .weaken))
    (C : HasType B Γ c (isSegal (.diagram K D)))
    (U : HasType B Γ d (isSegal D)) (F : HasType B Γ f (.diagram K D))
    (G : HasType B Γ g (.diagram K D)) :
    IsoData B Γ (isos (.diagram K D) c f g) (pointIso K D d f g) := by
  let i := giveIso C U F G
  let j := takeIso C U F G ax
  let L := isosForm C F G
  let R := pointIsoForm U F G
  refine ⟨_,_,Functions.inverse w i.1.typed j.1.typed ?_ ?_⟩
  · have h := matchApply R j.2 L i.1.typed.expand
    rw [expand_snoc] at h
    have p := (j.1.typed.wkArrow L).applyArrow i.1.typed.expand
    have q := L.newest
    rw [isos_sub,Ty.diagram_sub] at p q ⊢
    let l := wkDiagram F L
    let r := wkDiagram G L
    exact isoPath (w.wk L) (diagramSegal C L) l r p q
      (compDetect (isoArrow l r p) (isoArrow l r q) (h.trans i.2.sym))
  · have h := matchApply L i.2 R j.1.typed.expand
    rw [expand_snoc] at h
    have p := (i.1.typed.wkArrow R).applyArrow j.1.typed.expand
    have q := R.newest
    rw [pointIso_sub] at p q ⊢
    exact ext (weak ax R) p q (isoPath (insideWeak o R) (overSegal K (weakSegal U R))
      (wkDiagram F R).openSection (wkDiagram G R).openSection p.openSection q.openSection (h.sym.trans j.2))

end Shapes
end RSTT.RezkComparison.Internal
