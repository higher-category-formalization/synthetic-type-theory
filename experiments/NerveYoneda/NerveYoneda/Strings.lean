import NerveYoneda.Elements

/-!
# Strings in the typed Grothendieck category

An arrow above a fixed base arrow is a proof of the action equality. Hence
once the base string is given, the remaining identity and composition laws
hold by proof irrelevance. The comparison retains every vertex and edge,
and commutes with all simplicial operators.
-/
namespace RSTT.Simplicial.Transfer.NerveYoneda
open Double Geometric Geometric.Nerves
universe u v r s w t

namespace Family
variable {C : Cat.{u,v}} {F : Family.{u,v,w} C} {m n k l : Nat}

structure Displayed (F : Family C) (s : C.String m) where
  obj : ∀ i, F.obj (s.obj i)
  arrow : ∀ i j (p : i ≤ j), F.map (edge s p) (obj i) = obj j

namespace Displayed
variable {s : C.String m}

@[ext] theorem ext {u v : Displayed F s} (h : ∀ i, u.obj i = v.obj i) : u = v := by
  have e := funext h
  cases u; cases v; cases e; rfl

def edgeOver (d : Displayed F s) {i j} (p : i ≤ j) :
    Maps (F := F) ⟨s.obj i,d.obj i⟩ ⟨s.obj j,d.obj j⟩ := ⟨edge s p, d.arrow _ _ p⟩

theorem identity (d : Displayed F s) (i) : d.edgeOver (Fin.le_refl i) = Maps.id _ :=
  Maps.ext (edge_id _ _)

theorem compose (d : Displayed F s) {i j k} (p : i ≤ j) (q : j ≤ k) :
    (d.edgeOver p).seq (d.edgeOver q) = d.edgeOver (Fin.le_trans p q) :=
  Maps.ext (edge_seq _ p q)

def reindex (d : Displayed F s) (a : Arrow k m) : Displayed F (s.pull a) where
  obj i := d.obj (a i)
  arrow _ _ p := d.arrow _ _ (a.mono p)

def extend (x : F.obj (s.obj 0)) : Displayed F s where
  obj i := F.map (edge s (Fin.zero_le i)) x
  arrow _ _ p := (arrowOf (F := F) ⟨s,x⟩ p).acts

theorem extend_zero (x : F.obj (s.obj 0)) : (extend (F := F) (s := s) x).obj 0 = x :=
  (congrArg (fun k => F.map k x) (edge_id s 0)).trans (F.id _ _)

theorem extend_unique (d : Displayed F s) : extend (F := F) (s := s) (d.obj 0) = d :=
  ext fun i => d.arrow 0 i (Fin.zero_le _)

theorem extend_reindex (x : F.obj (s.obj 0)) (a : Arrow k m) :
    (extend (F := F) (s := s) x).reindex a =
      extend (F := F) (s := s.pull a) (F.map (edge s (Fin.zero_le (a 0))) x) :=
  (extend_unique ((extend (F := F) (s := s) x).reindex a)).symm

end Displayed

def elementNerve (F : Family C) : Double where
  level m _ := Σ s : C.String m, Displayed F s
  pull a _ z := ⟨z.1.pull a, z.2.reindex a⟩
  id _ := rfl
  comp _ _ _ _ _ := rfl

def forget (F : Family C) : Hom F.elementNerve C.object where
  app z := z.1
  nat _ _ _ := rfl

def elementComparison (F : Family C) : Double.Equiv F.total F.elementNerve where
  hom := {
    app z := ⟨z.1, Displayed.extend z.2⟩
    nat a _ z := congrArg (fun d => Sigma.mk (z.1.pull a) d)
      (Displayed.extend_reindex (F := F) (s := z.1) z.2 a).symm }
  inv := {
    app z := ⟨z.1, z.2.obj 0⟩
    nat a _ z := congrArg (fun x => Sigma.mk (z.1.pull a) x)
      (z.2.arrow 0 (a 0) (Fin.zero_le _)).symm }
  left z := congrArg (fun x => Sigma.mk z.1 x) (Displayed.extend_zero (F := F) (s := z.1) z.2)
  right z := congrArg (fun d => Sigma.mk z.1 d) (Displayed.extend_unique z.2)

theorem element_over (F : Family C) : F.forget.comp F.elementComparison.hom = F.π := rfl

end Family
end RSTT.Simplicial.Transfer.NerveYoneda
