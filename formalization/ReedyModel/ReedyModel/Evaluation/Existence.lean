import ReedyModel.Evaluation.Arguments
import ReedyModel.Evaluation.IdentityExistence
/-!
# Totality from functionality and preservation of partial readings

The induction constructs a name and a section simultaneously. There
is no initial assumption of existence of names or of term readings.
The only uses of preservation are conversion, the overlap of a binary
cover and the prescribed boundary of an introduction.
-/
namespace RSTT.Simplicial.Split.Geometry.Consistent
open Ordinary Descent Transfer Transfer.Double Families Graph
noncomputable section
universe u
variable {R : Evaluation.{u}} (h : Consistent R)
  {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
  {I : Cube sig} {φ ψ : Shape I} {D : Ty sig (n+1) m} {a b : Tm sig (n+1) m}

include h in
theorem abstractSection (i : Shape.Inclusion theory φ ψ) (w : WFContext B Γ)
    (d : Forms R (B.over ψ) (Γ.ps .weaken) D)
    (x : ReadsAt R (B.over φ) (Γ.ps .weaken) a D)
    (y : ReadsAt R (B.over ψ) (Γ.ps .weaken) b D)
    (z : TmEq (B.over φ) (Γ.ps .weaken) b a D) :
    ReadsAt R B Γ (.extLam ψ b) (.ext φ ψ D a) := by
  intro X e l
  have v := h.laws.over w.wf l ψ
  have u := h.laws.over w.wf l φ
  obtain ⟨T,k⟩ := d v
  have c := h.laws.boundary w.wf i k
  obtain ⟨s,f⟩ := h.atName x u c
  obtain ⟨t,g⟩ := h.atName y v k
  have q := h.sub (h.laws.restrict w.wf i) g
  rw [Tm.ps_id,Tm.sub_id] at q
  let r : Graph.Body i T s := ⟨t,h.unique c.presented (h.preserve u z c q) f⟩
  exact ⟨_,.ext i k f,_,h.extensions.close i r g⟩

def ExistsAt (R : Evaluation.{u}) (B : Base theory.bare n) (Γ : Ctx sig n m) :
    Judgment sig n m → Prop
  | .ty A => Forms R B Γ A
  | .tm x A => ReadsAt R B Γ x A
  | _ => True

include h

set_option maxHeartbeats 1100000 in
theorem all {z : Judgment sig n m} (d : Derivation B Γ z) : ExistsAt R B Γ z := by
  induction d with
  | symbolF e => simp [Theory.bare] at e
  | unitF => exact fun _ => ⟨_,.unit⟩
  | pathF _ _ _ j x y =>
    intro X e v
    obtain ⟨T,k⟩ := j v
    obtain ⟨_,s⟩ := h.atName x v k
    obtain ⟨_,t⟩ := h.atName y v k
    exact ⟨_,.path k s t⟩
  | piF d _ j k =>
    intro X e v
    obtain ⟨_,a⟩ := j v
    obtain ⟨_,b⟩ := k (h.laws.snoc d.regular.ctx.wf v a)
    exact ⟨_,.pi a b⟩
  | sigmaF d _ j k =>
    intro X e v
    obtain ⟨_,a⟩ := j v
    obtain ⟨_,b⟩ := k (h.laws.snoc d.regular.ctx.wf v a)
    exact ⟨_,.sigma a b⟩
  | extF i w _ _ _ d x =>
    intro X e v
    obtain ⟨_,k⟩ := d (h.laws.over w.wf v _)
    obtain ⟨_,s⟩ := h.atName x (h.laws.over w.wf v _) (h.laws.boundary w.wf i k)
    exact ⟨_,.ext i k s⟩
  | var _ i _ => exact fun v => ⟨_,v i,_,h.var _ i⟩
  | unit => exact fun _ => ⟨_,.unit,_,h.unit _⟩
  | introId _ s => exact h.refl s
  | idElim d _ _ u y z => exact h.elim d.regular.ctx.wf u y z
  | lam d _ j b =>
    intro X e v
    obtain ⟨_,k⟩ := j v
    obtain ⟨_,t,_,r⟩ := b (h.laws.snoc d.regular.ctx.wf v k)
    exact ⟨_,.pi k t,_,h.products.abs r⟩
  | app f _ p q => exact h.applyArg f.regular.ctx.wf p q
  | pair d _ _ _ j k x y =>
    intro X e v
    obtain ⟨_,a⟩ := j v
    have w := d.regular.ctx.wf
    obtain ⟨_,b⟩ := k (h.laws.snoc w v a)
    obtain ⟨_,s⟩ := h.atName x v a
    obtain ⟨_,t⟩ := h.atName y v (h.instantiated w b s)
    exact ⟨_,.sigma a b,_,h.products.pair s t⟩
  | fst _ k =>
    intro X e v
    obtain ⟨_,a,_,r⟩ := k v
    cases a with
    | sigma a _ => exact ⟨_,a,_,(h.products.components r).1⟩
  | snd d k =>
    intro X e v
    obtain ⟨_,a,_,r⟩ := k v
    cases a with
    | sigma _ c =>
      obtain ⟨s,t⟩ := h.products.components r
      exact ⟨_,h.instantiated d.regular.ctx.wf c s,_,t⟩
  | conv _ t k _ =>
    intro X e v
    obtain ⟨_,a,r⟩ := k v
    exact ⟨_,(h.convert t v).mp a,r⟩
  | abort f _ j =>
    intro X e v
    obtain ⟨_,a⟩ := j v
    exact ⟨_,a,_,h.void _ f _⟩
  | glue d _ _ _ t c x y _ => exact h.paste d c x y t
  | extIntro i w _ _ _ z _ d x y _ => exact h.abstractSection i w d x y z
  | evalAt _ t v _ p _ => exact h.eval t v p
  | symbolEq | nil | snoc | tyRefl | tySym | tyTrans | pathEq | piEq | sigmaEq | extEq
  | refl | sym | trans | eqConv | jBeta | jEq | reflEq | lamEq | appEq | pairEq | fstEq
  | sndEq | piBeta | piEta | fstBeta | sndBeta | sigmaEta | abortEq | betaL | betaR
  | eta | glueEq | boundary | extBeta | extEta | extLamEq | evalEq | point | pointOn
  | star => trivial

theorem total : Total R := by
  intro n m B Γ X e a A T v d k
  exact h.atName (h.all d) v k

theorem graph : Graph R := ⟨h.laws,h.total⟩

end
end RSTT.Simplicial.Split.Geometry.Consistent
