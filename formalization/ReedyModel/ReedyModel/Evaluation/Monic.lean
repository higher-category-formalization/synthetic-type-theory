import ReedyModel.PathChoice
import ReedyModel.Displays
/-!
# The ordinary grammar generated from the unit type

This property is special to the signature without external generators.
An external object and an arbitrary family over it need not be monic.
-/
namespace RSTT.Simplicial.Split
open Ordinary Transfer Transfer.Double Families
noncomputable section
universe u
namespace InjectiveDisplay
variable {E B F V W : Double.{u}} {p : Hom E B} {q : Hom F V}

theorem drop (hp : InjectiveDisplay p) (a : Hom W B) :
    InjectiveDisplay (Sec.drop p a) := by
  constructor
  intro m n x y e
  exact Subtype.ext (Prod.ext e (hp.inj (x.property.trans
    ((congrArg a.app e).trans y.property.symm))))

theorem pi (hq : InjectiveDisplay q) (p : Hom E B) :
    InjectiveDisplay (function p q) := by
  constructor
  intro m n x y e
  apply Cell.ext e
  intro k l i j z s t
  exact (hq.drop (ev p V)).inj ((x.over i j z s).trans (y.over i j z t).symm)

theorem sigma (hp : InjectiveDisplay p) (hq : InjectiveDisplay q) :
    InjectiveDisplay (sum p q) := by
  constructor
  intro m n x y e
  exact (hq.drop (ev p V)).inj ((hp.drop (proj p V)).inj e)

theorem extension (hp : InjectiveDisplay p) {K L : Double.{0}} (i : Hom K L) :
    InjectiveDisplay (Extension.display i p) := by
  constructor
  intro m n x y e
  have h : p.comp x = p.comp y := congrArg (fun z => z.val.1) e
  exact Hom.ext fun z => hp.inj (Hom.at h z)

theorem sections (hp : InjectiveDisplay p) {a : Hom W B} (s t : Sec p a) : s = t :=
  Sec.ext (Hom.ext fun z => hp.inj (Hom.at (s.lies.trans t.lies.symm) z))

end InjectiveDisplay

namespace Geometry.Layout

def KeepsPaths : Prop := ∀ A : Obj.{u}, InjectiveDisplay A.p → InjectiveDisplay (paths A).q

theorem monic (h : KeepsPaths.{u}) {n m} (A : Ty sig n m) :
    InjectiveDisplay (ofTy.{u} A).p :=
  match A with
  | .unit | .symbol .. => ⟨fun {_ _ _ _} u => u⟩
  | .path T _ _ => h (ofTy T) (monic h T)
  | .pi _ T => (monic h T).pi _
  | .sigma T U => (monic h T).sigma (monic h U)
  | .ext φ ψ T _ => by
    change InjectiveDisplay (extension φ ψ (ofTy T)).p
    unfold extension
    by_cases d : Nonempty (Shape.Inclusion theory φ ψ)
    · rw [dite_eq_left d]
      exact (monic h T).extension _
    · rw [dite_eq_right d]
      exact ⟨fun {_ _ _ _} u => u⟩

end Geometry.Layout
end
end RSTT.Simplicial.Split
