import Foundation.Semantics.Descent.Change
import Diagrams.Geometry.Pasting

/-! The two restricted ordinary contexts jointly determine any term
in a fixed fiber. No comparison of raw terms on different fibers is used. -/
namespace RSTT.Simplicial.Split.Geometry
open Ordinary Transfer Transfer.Double Families Descent Descent.Coordinates
universe u
variable {R : Rule.{u}} {n m : Nat} {B : Base theory.bare n} {Γ : Ctx sig n m}
  {X E : Double.{u}} {p q : Tope sig n}

def strengthen (r : Hom X (base B)) (p : Tope sig n) : Hom (face r p) (base (B.add p)) where
  app z := ((r.app z.val).1,⟨(r.app z.val).2.val,(r.app z.val).2.property.1,by
    intro q h
    rcases List.mem_cons.mp h with e|k
    · subst q; exact z.property
    · exact (r.app z.val).2.property.2 _ k⟩)
  nat i j z := by
    apply Prod.ext
    · exact (show ∀ a b : PUnit.{u+1}, a = b from fun _ _ => Subsingleton.elim _ _) _ _
    · exact Subtype.ext (congrArg (fun w => w.2.val) (r.nat i j z.val))

theorem factors {Z : Double.{u}} (r : Hom X (base B)) (t : Hom Z X)
    (s : Hom Z (base (B.add p))) (h : Form B.cube p) (w : WFContext B Γ)
    (e : (Split.split R).Cartesian ((ground R).act (Coordinates.inclusion w h).ok.base) r s t) :
    ∃ u : Hom (face r p) Z, t.comp u = inc r p := by
  obtain ⟨u,_,k,_⟩ := e.factor (strengthen r p) (inc r p) rfl
  exact ⟨u,k⟩

theorem empty_terms (r : Hom X (base B)) (h : Holds B .bot)
    (x y : Element R X) (e : x.type = y.type) : x = y := by
  obtain ⟨d,f⟩ := x
  obtain ⟨d',g⟩ := y
  obtain rfl := (Family.mk.inj e).1
  exact congrArg (Element.mk d) (Hom.ext fun z => False.elim (trueAt (r.app z).2 h))

theorem detect (r : Hom X (base B)) (h : Holds B (.disj p q))
    (x y : Element R X) (e : x.type = y.type)
    (l : x.pull (inc r p) = y.pull (inc r p))
    (k : x.pull (inc r q) = y.pull (inc r q)) : x = y := by
  obtain ⟨d,f⟩ := x
  obtain ⟨d',g⟩ := y
  obtain rfl := (Family.mk.inj e).1
  exact congrArg (Element.mk d) (separated h r f g
    (eq_of_heq (Element.mk.inj l).2) (eq_of_heq (Element.mk.inj k).2))

variable {D : Coordinates theory.bare (Split.split R)}

theorem separation (L : D.Basic) (e : D.base = ground R)
    (h : Holds B (.disj p q)) (w : WFContext B Γ)
    (x y : Element R (D.obj (fiber w))) (t : x.type = y.type)
    (l : x.pull (L.eval (Coordinates.inclusion w (leftForm h))) = y.pull (L.eval (Coordinates.inclusion w (leftForm h))))
    (k : x.pull (L.eval (Coordinates.inclusion w (rightForm h))) = y.pull (L.eval (Coordinates.inclusion w (rightForm h)))) :
    x = y := by
  cases D with
  | mk G obj erase proj ty val =>
    change G = _ at e
    subst G
    apply detect (erase (fiber w)) h x y t
    · obtain ⟨u,hu⟩ := factors (R := R) (B := B) (Γ := Γ) (erase (fiber w))
        (L.eval (Coordinates.inclusion w (leftForm h))) (erase (fiber (w.weaker (leftForm h)))) (leftForm h) w
        (L.faces_cartesian w (w.weaker (leftForm h)) (Coordinates.inclusion w (leftForm h)).ok.base)
      erw [← hu]
      exact congrArg (fun v => Element.pull v u) l
    · obtain ⟨u,hu⟩ := factors (R := R) (B := B) (Γ := Γ) (erase (fiber w))
        (L.eval (Coordinates.inclusion w (rightForm h))) (erase (fiber (w.weaker (rightForm h)))) (rightForm h) w
        (L.faces_cartesian w (w.weaker (rightForm h)) (Coordinates.inclusion w (rightForm h)).ok.base)
      erw [← hu]
      exact congrArg (fun v => Element.pull v u) k

/-- Only computation on the two faces remains to be checked for a
candidate interpretation of raw gluing trees. -/
theorem covers (L : D.Coherent) (e : D.base = ground R)
    (compute : ∀ {n m} {B : Base theory.bare n} {Γ : Ctx sig n m} {p q A a b},
      Holds B (.disj p q) → IsType B Γ A →
      HasType (B.add p) Γ a A → HasType (B.add q) Γ b A →
      TmEq (B.add (.conj p q)) Γ a b A → D.TermEq (B.add (.conj p q)) Γ a b A →
      D.TermEq (B.add p) Γ (.glue p q a b) a A ∧ D.TermEq (B.add q) Γ (.glue p q a b) b A) :
    D.Covers where
  toCoherent := L
  empty := by
    cases D with
    | mk G obj erase proj ty val =>
      change G = _ at e
      subst G
      intro n m B Γ h w x y t
      exact empty_terms (B := B) (R := R) (erase (fiber w)) h x y t
  separated := fun h w x y t l k => separation L.toBasic e h w x y t l k
  branches := compute

end RSTT.Simplicial.Split.Geometry
