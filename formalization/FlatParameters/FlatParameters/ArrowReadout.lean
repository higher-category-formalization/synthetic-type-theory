import FlatParameters.ArrowComponent

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace ArrowIdentity
open RelativeGluing (Map Product Glue)
open Diagram38 (R decode)
open Transpose (add)


theorem readout {Γ : Env} {x f g h a c w p : Expr}
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (ha : Judges Γ a (Display.sections x Realization.segalCode g))
    (hc : Judges Γ c (Categories.pointRezk x g))
    (hw : Judges Γ w (Categories.coherent (Product x) (Glue x f g h)))
    (hp : Judges Γ p (GlueLift.Preserves (Product x) (Glue x f g h)
      (MarkedRows.pulled x g) (MarkedRows.project x f g h))) :
    ∃ e, Judges Γ e (.two .ident (decode x (Glue x f g h) w) (R x f g h)) := by
  have s : SubOK VerticalTransport.Open.scope.env Γ (add (add (VerticalTransport.args x f g h a c) w) p) :=
    VerticalTransport.assign hx hf hg hh ha hc hw hp
  have t : SubOK VerticalTransport.Open.point.env (Γ.bind x)
      (lift (add (add (VerticalTransport.args x f g h a c) w) p)) :=
    s.under (μ:=.plain) (b:=VerticalTransport.Open.x 18)
  have l := MarkedRows.fromOpen (σ:=VerticalTransport.Open.point) t Over.ready
  rw [Over.rawEq] at l
  have k := l.applyFn (pointTyped (Γ.bind x))
  have d := Diagram38.decodeTyped hx (RelativeGluing.glueTyped hx hf hg hh) hw
  have r := Diagram38.RTyped hx hf hg hh
  have v := Diagram38.arrowTypeTyped Γ
  have q := k.conv (Judges.ident (v.wk x) ((d.wkFn x).applyFn .here)
    ((r.wkFn x).applyFn .here)) (Over.atValues x f g h w)
  exact ⟨_,Ext.bodyTyped hx (v.wk x) d r (.lam hx q)⟩

end ArrowIdentity
end RSTT.FlatParameters.Derivation
