import RezkComparison.ShapeRezk

/-! Standalone applications at an arbitrary signature and in open contexts. -/
namespace RSTT.RezkComparison.Internal

open RSTT.Simplicial RSTT.Simplicial.Segal Ordinary

variable {decls : List (Arity sig)} {n m l : Nat}
  {B : Base (Language.mk theory decls) n} {Γ : Ctx sig n m} {Δ : Ctx sig n l}
  {A D E : Ty sig n m} {σ : TSub sig n m l}
  {x y z c d f g h a b u v i j k : Tm sig n m}
  {I : Cube sig} {K : Shape I} {s : Point sig n}

set_option maxRecDepth 4096
set_option maxHeartbeats 750000

namespace SectionTests

def completeData (r : Witness B Γ (rezk D)) : Witness B Γ (complete D r.term.fst) := by
  have z := Derivation.snd r.typed
  rw [complete_sub,Ty.drop_inst] at z
  exact z.witness

/-- Instantiate the original path-induction comparison at the actual identity. -/
def atIdentity (r : Witness B Γ (rezk D)) (p : HasType B Γ x D) (q : HasType B Γ y D) :
    Witness B Γ ((Ty.path D x y).isEquiv (isos D r.term.fst x y)
      (idtoiso D r.term.fst x y (identityIso (.fst r.typed) p).term)) :=
  idtoisoEquiv (completeData r) p q (identityIso (.fst r.typed) p).typed

variable (w : WeakFunext B Γ)

example (X : IsType B Γ A) (r : Witness B Γ (rezk D))
    (p : HasType B Γ f (A.arrow D)) (q : HasType B Γ g (A.arrow D)) :
    Witness B Γ ((Ty.path (A.arrow D) f g).isEquiv
      (isos (A.arrow D) (theorem109 w X r).term.fst f g)
      (idtoiso (A.arrow D) (theorem109 w X r).term.fst f g
        (identityIso (.fst (theorem109 w X r).typed) p).term)) :=
  atIdentity (theorem109 w X r) p q

example (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (e : Edge B Γ (A.arrow D) f g a) (q : HasType B Γ v (pointBi A D d f g a)) :
    Contr B Γ ((bi (A.arrow D) c f g a).fiber (pointBi A D d f g a) (theorem103 w C U e).forward v) :=
  (theorem103 w C U e).equiv.atFiber q

example (C : HasType B Γ c (isSegal (A.arrow D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (A.arrow D)) (G : HasType B Γ g (A.arrow D))
    (q : HasType B Γ v (pointIso A D d f g)) :
    Contr B Γ ((isos (A.arrow D) c f g).fiber (pointIso A D d f g) (giveIso C U F G).1.term v) :=
  (theorem104 w C U F G).equiv.atFiber q

variable (ax : Relative.Funext B Γ (.empty I) K)
    (o : WeakFunext (B.over K) (Γ.ps .weaken))

example (r : Witness B Γ (rezk D)) (p : HasType B Γ f (.diagram K D))
    (q : HasType B Γ g (.diagram K D)) :
    Witness B Γ ((Ty.path (.diagram K D) f g).isEquiv
      (isos (.diagram K D) (Shapes.theorem109 w ax r).term.fst f g)
      (idtoiso (.diagram K D) (Shapes.theorem109 w ax r).term.fst f g
        (identityIso (.fst (Shapes.theorem109 w ax r).typed) p).term)) :=
  atIdentity (Shapes.theorem109 w ax r) p q

example (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (e : Edge B Γ (.diagram K D) f g a) (q : HasType B Γ v (Shapes.pointBi K D d f g a)) :
    Contr B Γ ((bi (.diagram K D) c f g a).fiber (Shapes.pointBi K D d f g a)
      (Shapes.theorem103 w ax o C U e).forward v) :=
  (Shapes.theorem103 w ax o C U e).equiv.atFiber q

example (C : HasType B Γ c (isSegal (.diagram K D))) (U : HasType B Γ d (isSegal D))
    (F : HasType B Γ f (.diagram K D)) (G : HasType B Γ g (.diagram K D))
    (q : HasType B Γ v (Shapes.pointIso K D d f g)) :
    Contr B Γ ((isos (.diagram K D) c f g).fiber (Shapes.pointIso K D d f g)
      (Shapes.giveIso C U F G).1.term v) :=
  (Shapes.theorem104 w ax o C U F G).equiv.atFiber q

end SectionTests
end RSTT.RezkComparison.Internal
