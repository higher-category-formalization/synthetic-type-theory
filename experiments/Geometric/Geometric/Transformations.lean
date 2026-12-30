import Geometric.Squares

/-!
# Recovering ordinary natural transformations

An arrow between nerve maps has components satisfying the ordinary
naturality equation. Conversely, such components give an actual
bisimplicial map on the product with the interval. The cross edges
are forced by one of the two triangles of the naturality square.
-/
namespace RSTT.Simplicial.Transfer.Geometric.Nerves
open Double
universe u v w r
variable {C : Cat.{u,v}} {D : Cat.{w,r}} {m n : Nat}

structure Transformation (F G : Functor C D) where
  app : C.Obj → D.Mor
  src : ∀ x, D.src (app x) = F.obj x
  tgt : ∀ x, D.tgt (app x) = G.obj x
  natural : ∀ f, D.seq (F.mor f) (app (C.tgt f)) = D.seq (app (C.src f)) (G.mor f)

variable {F G : Hom C.object D.object}

def toNat (α : Directed F G) : Transformation (toFunctor F) (toFunctor G) :=
  ⟨component α, component_src α, component_tgt α, natural α⟩

theorem interval_cases (a : Arrow 1 1) : a = constAt 0 ∨ a = .id 1 ∨ a = constAt 1 := by
  have e := a.mono (show (0 : Fin 2) ≤ 1 by decide)
  have t : (a 0 = 0 ∧ a 1 = 0) ∨ (a 0 = 0 ∧ a 1 = 1) ∨ (a 0 = 1 ∧ a 1 = 1) :=
    (show ∀ i j : Fin 2, i ≤ j → (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨
      (i = 1 ∧ j = 1) by decide) _ _ e
  rcases t with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
  · exact .inl (Arrow.pair_ext h k)
  · exact .inr (.inl (Arrow.pair_ext h k))
  · exact .inr (.inr (Arrow.pair_ext h k))

def sample (α : Directed F G) (f : C.Mor) (a : Arrow 1 1) :=
  (α.run.app (n := 0) (arrow C f,a)).mor 0 1 (by decide)

theorem sample_eq {α β : Directed F G} (h : ∀ x, component α x = component β x)
    (f : C.Mor) (a : Arrow 1 1) : sample α f a = sample β f a := by
  rcases interval_cases a with rfl|rfl|rfl
  · exact congrArg (fun y : D.String 1 => y.mor 0 1 (by decide))
      (Hom.at (α.src.trans β.src.symm) (n := 0) (arrow C f))
  · change mixed α f = mixed β f
    rw [← first α, ← first β, h]
  · exact congrArg (fun y : D.String 1 => y.mor 0 1 (by decide))
      (Hom.at (α.tgt.trans β.tgt.symm) (n := 0) (arrow C f))

theorem evaluate (α : Directed F G) (a : C.String m) (b : Arrow m 1)
    (i j : Fin (m+1)) (h : i ≤ j) :
    sample α (a.mor i j h) (b.comp (.two h)) = (α.run.app (n := n) (a,b)).mor i j h := by
  have e : arrow C (a.mor i j h) = a.pull (.two h) := arrow_ext rfl
  exact congrArg (fun y : D.String 1 => y.mor 0 1 (by decide))
    ((congrArg (fun z => α.run.app (n := 0) (z,b.comp (.two h))) e).trans
      (α.run.nat (.two h) (.vertex 0) (n := n) (a,b)))

theorem component_ext {α β : Directed F G} (h : ∀ x, component α x = component β x) : α = β := by
  apply Directed.ext
  apply Hom.ext
  intro m n z
  have e (i j : Fin (m+1)) (p : i ≤ j) :
      (α.run.app z).mor i j p = (β.run.app z).mor i j p :=
    (evaluate α z.1 z.2 i j p).symm.trans ((sample_eq h _ _).trans (evaluate β _ _ _ _ _))
  refine Cat.String.ext (fun i => ?_) e
  exact ((α.run.app z).src i i (Fin.le_refl _)).symm.trans
    ((congrArg D.src (e i i _)).trans ((β.run.app z).src i i _))

namespace Transformation
variable {P Q : Functor C D} (t : Transformation P Q)

@[ext] theorem ext {s t : Transformation P Q} (h : ∀ x, s.app x = t.app x) : s = t := by
  have e := funext h
  cases s; cases t; cases e; rfl

def obj (P Q : Functor C D) (i : Fin 2) (x : C.Obj) := if i = 0 then P.obj x else Q.obj x

def mor (i j : Fin 2) (f : C.Mor) :=
  if i = 0 then if j = 0 then P.mor f else D.seq (P.mor f) (t.app (C.tgt f))
  else Q.mor f

private theorem pair {i j : Fin 2} (h : i ≤ j) :
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) :=
  (show ∀ i j : Fin 2, i ≤ j → (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨
    (i = 1 ∧ j = 1) by decide) _ _ h

theorem mor_src {i j : Fin 2} (h : i ≤ j) (f : C.Mor) :
    D.src (t.mor i j f) = obj P Q i (C.src f) := by
  rcases pair h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact P.src f
  · exact (D.first _ _ ((P.tgt f).trans (t.src _).symm)).trans (P.src f)
  · exact Q.src f

theorem mor_tgt {i j : Fin 2} (h : i ≤ j) (f : C.Mor) :
    D.tgt (t.mor i j f) = obj P Q j (C.tgt f) := by
  rcases pair h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact P.tgt f
  · exact (D.last _ _ ((P.tgt f).trans (t.src _).symm)).trans (t.tgt _)
  · exact Q.tgt f

theorem mor_id (i : Fin 2) (x : C.Obj) : t.mor i i (C.id x) = D.id (obj P Q i x) := by
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl|rfl
  · exact P.id x
  · exact Q.id x

theorem mor_seq {i j k : Fin 2} (h : i ≤ j) (l : j ≤ k) {f g : C.Mor}
    (p : C.tgt f = C.src g) :
    D.seq (t.mor i j f) (t.mor j k g) = t.mor i k (C.seq f g) := by
  have link := (P.tgt f).trans ((congrArg P.obj p).trans (P.src g).symm)
  have tail := (P.tgt g).trans (t.src (C.tgt g)).symm
  rcases pair h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) k with rfl|rfl
    · exact (P.seq f g p).symm
    · change D.seq (P.mor f) (D.seq (P.mor g) (t.app (C.tgt g))) =
        D.seq (P.mor (C.seq f g)) (t.app (C.tgt (C.seq f g)))
      rw [P.seq _ _ p, C.last _ _ p, D.assoc _ _ _ link tail]
  · have e : k = 1 := (show ∀ k : Fin 2, 1 ≤ k → k = 1 by decide) _ l
    subst k
    change D.seq (D.seq (P.mor f) (t.app (C.tgt f))) (Q.mor g) =
      D.seq (P.mor (C.seq f g)) (t.app (C.tgt (C.seq f g)))
    have h₁ := (P.tgt f).trans (t.src (C.tgt f)).symm
    have h₂ := (t.tgt (C.tgt f)).trans ((congrArg Q.obj p).trans (Q.src g).symm)
    rw [D.assoc _ _ _ h₁ h₂, p, ← t.natural, P.seq _ _ p, C.last _ _ p,
      D.assoc _ _ _ link tail]
  · have e : k = 1 := (show ∀ k : Fin 2, 1 ≤ k → k = 1 by decide) _ l
    subst k
    exact (Q.seq f g p).symm

def act (a : C.String m) (b : Arrow m 1) : D.String m where
  obj i := obj P Q (b i) (a.obj i)
  mor i j h := t.mor (b i) (b j) (a.mor i j h)
  src i j h := (t.mor_src (b.mono h) _).trans (congrArg (obj P Q (b i)) (a.src i j h))
  tgt i j h := (t.mor_tgt (b.mono h) _).trans (congrArg (obj P Q (b j)) (a.tgt i j h))
  id i := (congrArg (t.mor (b i) (b i)) (a.id i)).trans (t.mor_id _ _)
  seq i j k h l :=
    (t.mor_seq (b.mono h) (b.mono l) ((a.tgt i j h).trans (a.src j k l).symm)).trans
      (congrArg (t.mor (b i) (b k)) (a.seq i j k h l))

def run : Hom (prod C.object intervalObject) D.object where
  app z := t.act z.1 z.2
  nat _ _ _ := rfl

end Transformation

def ofNat (t : Transformation (toFunctor F) (toFunctor G)) : Directed F G where
  run := t.run
  src := recover F
  tgt := recover G

theorem ofNat_app (t : Transformation (toFunctor F) (toFunctor G)) (x : C.Obj) :
    component (ofNat t) x = t.app x := by
  change D.seq ((toFunctor F).mor (C.id x)) (t.app (C.tgt (C.id x))) = _
  rw [(toFunctor F).id, C.tgt_id, ← t.src x, D.left]

theorem toNat_ofNat (t : Transformation (toFunctor F) (toFunctor G)) :
    toNat (ofNat t) = t := Transformation.ext (ofNat_app t)

theorem ofNat_toNat (α : Directed F G) : ofNat (toNat α) = α := component_ext (ofNat_app _)

end RSTT.Simplicial.Transfer.Geometric.Nerves
