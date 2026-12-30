import Diagrams.Split.Cones

/-! Local extension of sections along test maps. -/
namespace RSTT.Simplicial.Split
open Transfer Double Families
universe u
variable {B E V F X W Z : Double.{u}} {p : Hom E B} {a : Hom X B}
  {q : Hom F V} {b : Hom (Sec.context p a) V}

def Extends (p : Hom E B) (a : Hom X B) (i : Hom Z W) (g : Hom W X) : Prop :=
  ∀ s : Sec p ((a.comp g).comp i), ∃ t : Sec p (a.comp g), t.map.comp i = s.map

theorem extends_iff (i : Hom Z W) :
    Lifts i (Sec.drop p a) ↔ ∀ g, Extends p a i g := by
  constructor
  · intro h g s
    obtain ⟨l,e,k⟩ := h (Sec.extend (g.comp i) (p := p) (a := a) s) g rfl
    exact ⟨⟨(Sec.var p a).map.comp l,((Sec.var p a).pull l).lies.trans (congrArg a.comp k)⟩,
      congrArg (Sec.var p a).map.comp e⟩
  · intro h f g e
    obtain ⟨t,ht⟩ := h g ⟨_,((Sec.var p a).pull f).lies.trans (congrArg a.comp e)⟩
    exact ⟨Sec.extend g t, Hom.ext fun x => Subtype.ext (Prod.ext (Hom.at e.symm x)
      (Hom.at ht x)),rfl⟩

theorem extends_pi (i : Hom Z W) (g : Hom W X)
    (h : Extends q b (lift p (a.comp g) i) (lift p a g)) :
    Extends (function p q) (encode b).map i g := by
  intro s
  let c := b.comp (lift p a g)
  let j := lift p (a.comp g) i
  let z : Sec (function p q) (encode (a := (a.comp g).comp i) (c.comp j)).map :=
    ⟨s.map, s.lies.trans ((congrArg (fun k => Hom.comp k i) (name_pull b g).symm).trans
      (name_pull c i).symm)⟩
  obtain ⟨t,ht⟩ := h (applyAt _ z)
  refine ⟨⟨(lam t).map,(lam t).lies.trans (name_pull b g)⟩,?_⟩
  have e : t.pull j = applyAt _ z := Sec.ext ht
  exact (lam_natural t i).symm.trans ((congrArg (fun u => (lam u).map) e).trans
    (congrArg Sec.map (piEta z)))

theorem extends_sum (i : Hom Z W) (g : Hom W X)
    (h : Extends p a i g) (k : ∀ l : Hom W (Sec.context p a), Extends q b i l) :
    Extends (sum p q) (encode b).map i g := by
  intro s
  let c := b.comp (lift p a g)
  let z : Sec (sum p q) (encode (a := (a.comp g).comp i)
      (c.comp (lift p (a.comp g) i))).map :=
    ⟨s.map, s.lies.trans ((congrArg (fun r => Hom.comp r i) (name_pull b g).symm).trans
      (name_pull c i).symm)⟩
  obtain ⟨t,ht⟩ := h (first z)
  let l := Sec.extend g (p := p) (a := a) t
  let w : Sec q ((b.comp l).comp i) := ⟨(second z).map,(second z).lies.trans (by
    apply Hom.ext; intro m n x
    exact congrArg b.app (Subtype.ext (Prod.ext rfl (Hom.at ht.symm x))))⟩
  obtain ⟨y,hy⟩ := k l w
  let r := tuple (b := c) t y
  refine ⟨⟨r.map,r.lies.trans (name_pull b g)⟩,?_⟩
  apply Hom.ext; intro m n x
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ((Hom.at (name_pull b g) (i.app x)).trans (Hom.at s.lies x).symm) (Hom.at ht x))) (Hom.at hy x))

end RSTT.Simplicial.Split
