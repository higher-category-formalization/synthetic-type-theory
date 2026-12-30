import FamilyTransfer.Geometry.Recognize
import Diagrams.Interval

/-! Unique starts on the ordinal interval, stable under arbitrary parameters. -/
namespace RSTT.Simplicial.Transfer.NerveYoneda
open Double Geometric Geometric.Nerves
universe u v r s w t

structure StartLift {E : Double.{u}} {A : Double.{v}} (p : Hom E A) where
  lift : ∀ (W : Double.{w}) (f : Hom (prod W intervalObject) A) (a : Hom W E),
    p.comp a = f.comp (pinAt W 0) → Hom (prod W intervalObject) E
  over : ∀ W f a h, p.comp (lift W f a h) = f
  start : ∀ W f a h, (lift W f a h).comp (pinAt W 0) = a
  unique : ∀ W f a h (l : Hom (prod W intervalObject) E),
    p.comp l = f → l.comp (pinAt W 0) = a → l = lift W f a h

end RSTT.Simplicial.Transfer.NerveYoneda
