import OpenReedy.Determinacy

/-!
# Figure 4 in a tagged environment

Boundary computation uses the section's actual restriction equation.
At introduction this equation follows from determinacy on the smaller
shape. Opening and closing a section use the generic point and the
exponential adjunction.
-/
namespace RSTT.Simplicial.Split.Open.Ext
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {L : Profile} {t : Table.{u} L} {n m : Nat}
  {B : Stage n} {X : Double.{u}} {e : Env B m X}
  {I : Cube sig} {φ ψ : Shape I} {f : Tm sig n m}
  (h : WF B.cube B.faces) (i : Shape.Inclusion theory φ ψ)
  (T : FamilyAt (prod X (geo ψ))) (b : (T.pull (Families.base X (embed i))).Value)

include h in
theorem restrictMove (t : Table.{u} L) (e : Env B m X) :
    Move (varMode (@t)) (e.over ψ) (e.over φ) Point.var Tm.var (Families.base X (embed i)) := by
  refine ⟨⟨.restrict h i,?_⟩,fun j => ⟨j,rfl,rfl⟩⟩
  apply Hom.ext
  intro j k z
  apply Subtype.ext
  funext r
  cases r using Fin.cases <;> rfl

include h in
theorem restrictName {A : Ty sig (n+1) m} (x : Named (@t) (e.over ψ) A T) :
    Named (@t) (e.over φ) A (T.pull (Families.base X (embed i))) := by
  have y := x.action (restrictMove h i (@t) e)
  rw [Ty.ps_id,Ty.sub_id] at y
  exact y

include h in
theorem restrict {a : Tm sig (n+1) m} {v} (x : Eval (@t) (e.over ψ) a v) :
    Eval (@t) (e.over φ) a (v.pull (Families.base X (embed i))) := by
  have y := x.action (restrictMove h i (@t) e)
  rw [Tm.ps_id,Tm.sub_id] at y
  exact y

section Introduction
variable {H : Language sig} {D : Base H (n+1)} {Γ : Ctx sig (n+1) m}
  {A : Ty sig (n+1) m} {a a' : Tm sig (n+1) m} {s : T.Value}
  (j : HasType D Γ a A)
  (x : Eval (@t) (e.over ψ) a (T.elem s))
  (y : Eval (@t) (e.over φ) a ((T.pull (Families.base X (embed i))).elem b))

def body : Body i T b :=
  ⟨s,Eval.values (T := T.pull (Families.base X (embed i))) (s := s.pull (Families.base X (embed i)))
    (restrict h i x) y (BaseMap.enter (B := B) h φ).wf j⟩

include h j x y in
theorem extIntro : Eval (@t) e (.extLam ψ a)
    ((Tagged.Ty.extension i T b).elem (Extension.abstractBody (body h i T b j x y))) :=
  .extLam i (body h i T b j x y) x

include h j x y in
theorem extLamEq (x' : Eval (@t) (e.over ψ) a' (T.elem s)) :
    ∃ z : (Tagged.Ty.extension i T b).Value,
      Eval (@t) e (.extLam ψ a) ((Tagged.Ty.extension i T b).elem z) ∧
      Eval (@t) e (.extLam ψ a') ((Tagged.Ty.extension i T b).elem z) :=
  let u := body h i T b j x y
  ⟨_,.extLam i u x,.extLam i u x'⟩

end Introduction

variable {s : (Tagged.Ty.extension i T b).Value}
  (x : Eval (@t) e f ((Tagged.Ty.extension i T b).elem s))

theorem boundary {r : Point sig n} (hs : Typed B.cube r I) (d : Holds B (φ.atPoint r))
    (x : Eval (@t) e f ((Tagged.Ty.extension i T b).elem s)) :
    Eval (@t) e (.eval f r)
      (((T.pull (Families.base X (embed i))).elem b).pull
        (Families.pair (.id _) (point e.pts hs d))) := by
  have u : Holds B (ψ.atPoint r) := ⟨d.context,i.apply hs d.proof⟩
  let v : Body i T b := Extension.openBody (p := T.d.p) (a := T.name) (i := embed i) (b := b) s
  have k : (T.elem v.sectionOn).pull (Families.base X (embed i)) =
      (T.pull (Families.base X (embed i))).elem b :=
    congrArg (T.pull (Families.base X (embed i))).elem v.boundary
  rw [← k]
  exact Eval.eval i hs u x

include h x in
theorem openSection :
    Eval (@t) (e.over ψ) f.openSection
      (T.elem (Extension.openBody (p := T.d.p) (a := T.name) (i := embed i) (b := b) s).sectionOn) := by
  have y : Eval (@t) (e.over ψ) (f.ps .weaken)
      (((Tagged.Ty.extension i T b).elem s).pull (fst _ _)) :=
    (termMode (@t)).point h x ψ
  rw [Naturality.ext_elem] at y
  have d : Holds (B.over ψ) (ψ.atPoint (.var 0)) :=
    bySlot (BaseMap.enter (B := B) h ψ).wf .here
  exact Eval.eval i (.var 0) d y

include h x in
theorem extEta :
    Eval (@t) e (.extLam ψ f.openSection) ((Tagged.Ty.extension i T b).elem s) := by
  let v : Body i T b := Extension.openBody (p := T.d.p) (a := T.name) (i := embed i) (b := b) s
  have k : Extension.abstractBody v = s := Extension.eta _
  rw [← k]
  exact Eval.extLam i v (openSection h i T b x)

end
end RSTT.Simplicial.Split.Open.Ext
