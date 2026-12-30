import ReedyModel.Evaluation.Classifier

/-!
# Generic extension operations on an evaluation graph

The two operations act over the entire outer shape. Restriction to
an intermediate shape is obtained by mixed substitution. This also
accounts for the boundary on the empty shape.
-/
namespace RSTT.Simplicial.Split.Geometry.Graph
open Ordinary Descent Classifying Transfer Transfer.Double Families Parameter
noncomputable section
universe u
variable {R : Evaluation.{u}} (h : Graph R)
  {n m : Nat} {B : Base theory.bare n} {I : Cube sig} {J F : Shape I}
  {X : Double.{u}} {e : Geometry.Assignment B m X}

abbrev Body (i : Shape.Inclusion theory J F) (T : TypeOver (prod X (geo F)))
    (b : (T.pull (Families.base X (embed i))).Value) :=
  Extension.Body (i := embed i) (p := T.d.p) (a := T.name) b

structure Extensions (R : Evaluation.{u}) : Prop where
  openAt : ∀ {n m} {B : Base theory.bare n} {X : Double.{u}} {e : Geometry.Assignment B m X}
    {I : Cube sig} {J F : Shape I} (i : Shape.Inclusion theory J F)
    {T : TypeOver (prod X (geo F))} {b : (T.pull (Families.base X (embed i))).Value}
    {x} {s : (TypeOver.extension i T b).Value},
    R e x (TypeOver.extension i T b) s →
    R (e.over F) x.openSection T
      (Extension.openBody (p := T.d.p) (i := embed i) (a := T.name) (b := b) s).sectionOn
  close : ∀ {n m} {B : Base theory.bare n} {X : Double.{u}} {e : Geometry.Assignment B m X}
    {I : Cube sig} {J F : Shape I} (i : Shape.Inclusion theory J F)
    {T : TypeOver (prod X (geo F))} {b : (T.pull (Families.base X (embed i))).Value}
    {y} (v : Body i T b),
    R (e.over F) y T v.sectionOn →
    R e (.extLam F y) (TypeOver.extension i T b) (Extension.abstractBody v)

include h in
theorem restriction (a : Extensions R) : Restricts R := by
  intro n m B X e I J F i x A s w p
  let b := Restriction.noneOn (p := A.d.p) F A.name
  let T := A.pull (fst X (geo F))
  have t := a.openAt (.ofEmpty F) (T := T) (b := b) (s := s) p
  have q := h.sub (h.restrict w i) t
  rw [Tm.ps_id,Tm.sub_id] at q
  let v : Body (.ofEmpty J) (A.pull (fst X (geo J)))
      (Restriction.noneOn (p := A.d.p) J A.name) :=
    ⟨(Extension.openBody (p := T.d.p) (i := embed (.ofEmpty F))
      (a := T.name) (b := b) s).sectionOn.pull (Families.base X (embed i)),
      Sec.ext (Hom.ext fun z => False.elim z.2.property.2)⟩
  exact ⟨_,a.close (e := e) (.ofEmpty J) v q,rfl⟩

end
end RSTT.Simplicial.Split.Geometry.Graph
