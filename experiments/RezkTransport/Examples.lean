import RezkComparison.FunctorIso
import RezkComparison.RepresentedData

/-! Client tests for both presentations of RS 10.11 and the two path laws. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D : Ty sig n m} {P : Ty sig n (m+1)} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k e : Tm sig n m}

set_option maxRecDepth 4096
set_option maxHeartbeats 750000


example (S : HasType B Γ c (isSegal A)) (C : Covariant B Γ A P) (X : HasType B Γ x A)
    (E : HasType B Γ e (.path A x y)) (U : HasType B Γ u (fiberAt P x)) :
    Path B Γ (fiberAt P y)
      (action C.proof.term ((idtoiso A c x y (identityIso S X).term).app e).fst u)
      (.transport A P x y e u) :=
  theorem107 S C X E U

example (S : HasType B Γ c (isSegal A)) (T : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (X : HasType B Γ x A)
    (E : HasType B Γ e (.path A x y)) :
    Path B Γ (hom D (f.app x) (f.app y))
      (.postDiagram line f ((idtoiso A c x y (identityIso S X).term).app e).fst)
      ((idtoiso D d (f.app x) (f.app y) (identityIso T (F.applyArrow X)).term).app
        (.ap A D f x y e)).fst :=
  theorem108Edge S T F X E

example (w : WeakFunext B Γ) (S : HasType B Γ c (isSegal A)) (T : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (X : HasType B Γ x A) (Y : HasType B Γ y A)
    (E : HasType B Γ e (.path A x y)) :
    Path B Γ (isos D d (f.app x) (f.app y))
      (mapIso S T F X Y (pathIso S X Y E)).term
      ((idtoiso D d (f.app x) (f.app y) (identityIso T (F.applyArrow X)).term).app
        (.ap A D f x y e)) :=
  theorem108 w S T F X Y E

example (S : HasType B Γ c (isSegal A)) (X : HasType B Γ a A) (Y : HasType B Γ b A)
    (F : HasType B Γ f (Yoneda.maps A a (outgoing A b)))
    (H : HasType B Γ k (Represented.fiberwise A a b f)) :
    Witness B Γ (bi A c b a ((f.app a).app (identity a))) :=
  theorem1011 S X Y F H

example (S : HasType B Γ c (isSegal A)) (X : HasType B Γ a A) (Y : HasType B Γ b A)
    (K : HasType B Γ k (Represented.packed A a b)) :
    Witness B Γ (bi A c b a ((Yoneda.evid a).app (Represented.forward k))) :=
  Represented.result S X Y K

example (R : HasType B Γ c (rezk A)) (X : HasType B Γ a A) (Y : HasType B Γ b A)
    (K : HasType B Γ k (Represented.packed A a b)) : Path B Γ A b a :=
  Represented.identify R X Y K

end RSTT.RezkComparison.Internal
