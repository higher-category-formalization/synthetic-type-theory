import FamilyTransfer.NerveYoneda.Coslice

/-!
# Yoneda by transfer from the lifting calculation

The geometric operations are restriction along the identity point and
transport along the universal cylinder. Comparing these with evaluation
and functorial action gives the ordinary theorem and full faithfulness.
-/
namespace RSTT.Simplicial.Transfer.NerveYoneda
open Double Geometric Geometric.Nerves
universe u v r s w t

open Families Family

namespace Yoneda
variable {C : Cat.{u,v}} {F : Family.{u,v,w} C} {G : Family.{u,v,t} C}
  {x y z : C.Obj}

abbrev Sections (x : C.Obj) (F : Family C) := Sec F.π (represent x).π

def evaluation (g : NatMap (represent x) F) : F.obj x := g.app x (Between.id x)

def inverse (a : F.obj x) : NatMap (represent x) F where
  app _ f := F.map f a
  natural f g := (F.seq g f a).symm

def restrict (s : Sections x F) : Sec F.π (constant Families.one x) := s.pull (origin x)

def extend (a : Sec F.π (constant Families.one x)) : Sections x F :=
  (coneBase x).extend F.starts a

theorem restrict_extend (a : Sec F.π (constant Families.one x)) : restrict (extend a) = a :=
  (coneBase x).evaluate_extend F.starts F.starts a

theorem extend_restrict (s : Sections x F) : extend (restrict s) = s :=
  (coneBase x).extend_evaluate F.starts s (contract x) (contract_over x)

/-- Evaluation is literally restriction of the realized family map. -/
theorem realized_evaluation (g : NatMap (represent x) F) :
    restrict (realize g) = atElement (F := F) Families.one (evaluation g) := rfl

/-- The realized ordinary inverse is transport of the input along the cone. -/
theorem realized_inverse (a : F.obj x) :
    realize (inverse (F := F) a) = extend (atElement (F := F) Families.one a) := by
  apply Sec.ext
  apply Hom.ext
  intro m n z
  let s := extend (atElement (F := F) Families.one a)
  exact (congrArg (fun b => Sigma.mk z.1 b) (cone_action (F := F) a z).symm).trans
    (unpack s z).symm

theorem atElement_inj {a b : F.obj x}
    (h : atElement (F := F) Families.one a = atElement (F := F) Families.one b) : a = b :=
  eq_of_heq (Sigma.mk.inj (Hom.at (congrArg Sec.map h) (m := 0) (n := 0) ())).2

/-- RS 9.1, first composite, transferred through the point comparison. -/
theorem evaluation_inverse (a : F.obj x) : evaluation (inverse (F := F) a) = a := by
  apply atElement_inj (F := F)
  rw [← realized_evaluation, realized_inverse, restrict_extend]

/-- RS 9.1, second composite, transferred through the comparison of sections. -/
theorem inverse_evaluation (g : NatMap (represent x) F) :
    inverse (F := F) (evaluation g) = g := by
  have h : realize (inverse (F := F) (evaluation g)) = realize g := by
    rw [realized_inverse, ← realized_evaluation, extend_restrict]
  exact (read_realize _).symm.trans ((congrArg Family.read h).trans (read_realize g))

theorem determination (g : NatMap (represent x) F) (f : Between C x y) :
    g.app y f = F.map f (evaluation g) :=
  congrArg (fun k : NatMap (represent x) F => k.app y f) (inverse_evaluation g).symm

/-- RS 9.2, natural in the family. -/
theorem evaluation_natural (g : NatMap (represent x) F) (h : NatMap F G) :
    evaluation (g.seq h) = h.app x (evaluation g) := rfl

theorem inverse_natural (a : F.obj x) (h : NatMap F G) :
    (inverse (F := F) a).seq h = inverse (F := G) (h.app x a) :=
  NatMap.ext fun _ f => (h.natural f a).symm

theorem evaluation_base (f : Between C x y) (g : NatMap (represent x) F) :
    evaluation ((precompose f).seq g) = F.map f (evaluation g) :=
  (congrArg (g.app y) (Between.right f)).trans (determination g f)

theorem inverse_base (f : Between C x y) (a : F.obj x) :
    (precompose f).seq (inverse (F := F) a) = inverse (F := F) (F.map f a) :=
  NatMap.ext fun _ g => F.seq f g a

/-- RS 9.3–9.4. The covariant representables embed the opposite category. -/
theorem full (g : NatMap (represent y) (represent x)) :
    precompose (evaluation g) = g :=
  inverse_evaluation g

theorem faithful {f g : Between C x y} (e : precompose f = precompose g) : f = g :=
  (evaluation_inverse (F := represent x) f).symm.trans
    ((congrArg evaluation e).trans (evaluation_inverse (F := represent x) g))

theorem embedding_id (x : C.Obj) : precompose (Between.id x) = NatMap.id (represent x) :=
  NatMap.ext fun _ g => Between.left g

theorem embedding_seq (f : Between C x y) (g : Between C y z) :
    precompose (f.seq g) = (precompose g).seq (precompose f) :=
  NatMap.ext fun _ h => Between.assoc f g h

/-- The same precomposition formula holds for an arbitrary map over the base. -/
theorem full_display (s : Sections y (represent x)) :
    realize (precompose (evaluation (Family.read s))) = s := by
  rw [full, realize_read]

end Yoneda
end RSTT.Simplicial.Transfer.NerveYoneda
