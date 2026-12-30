import TriangulatedModel.ThickSite
import TriangulatedModel.Interval

/-! # The represented interval is still a bounded distributive lattice -/
open CategoryTheory Opposite TinyInterval.Derived
open scoped Simplicial
namespace RSTT.IntervalSite
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000


variable {X Y : Object}
abbrev Value (X : Object) := Map X I

def fields (i : Value X) :
    (Points X → Fin 2) × (Points X × Points X → Fin 2 × Fin 2) :=
  (i.base,i.pair)

theorem faithful : Function.Injective (fields (X := X)) := by
  intro i j e
  apply Map.ext
  · exact fun x => congrFun (congrArg Prod.fst e) x
  · exact fun x y => congrFun (congrArg Prod.snd e) (x,y)

def inf (i j : Value X) : Value X where
  base := show Points X →o Fin 2 from i.base ⊓ j.base
  pair z := show Fin 2 × Fin 2 from i.pair z ⊓ j.pair z
  agrees x y c := by rw [i.agrees x y c,j.agrees x y c]; rfl

def sup (i j : Value X) : Value X where
  base := show Points X →o Fin 2 from i.base ⊔ j.base
  pair z := show Fin 2 × Fin 2 from i.pair z ⊔ j.pair z
  agrees x y c := by rw [i.agrees x y c,j.agrees x y c]; rfl

instance : LE (Value X) := ⟨fun i j => fields i ≤ fields j⟩
instance : LT (Value X) := ⟨fun i j => fields i < fields j⟩
instance : Min (Value X) := ⟨inf⟩
instance : Max (Value X) := ⟨sup⟩
instance : DistribLattice (Value X) :=
  Function.Injective.distribLattice fields faithful Iff.rfl Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl)

def constant (X : Object) (b : Fin 2) : Value X :=
  standard (show Points X →o Fin 2 from OrderHom.const _ b)

instance : BoundedOrder (Value X) where
  top := constant _ 1
  bot := constant _ 0
  le_top a := show fields a ≤ ⊤ from le_top
  bot_le a := show ⊥ ≤ fields a from bot_le

def reindex (f : Y ⟶ X) : BoundedLatticeHom (Value X) (Value Y) where
  toFun i := f ≫ (show X ⟶ I from i)
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_top' := rfl

theorem distinct (X : Object) : (⊥ : Value X) ≠ ⊤ := by
  intro e
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg
    (fun f => f.base (Triangulated.Interval.origin X.shape)) e)

def global : Value unit ≃ Fin 2 where
  toFun f := f.base (0 : Fin 1)
  invFun := constant unit
  left_inv f := by
    have h : f = standard f.base := chain_rigid (d := ⦋0⦌) f
    refine Eq.trans ?_ h.symm
    apply congrArg standard
    apply OrderHom.ext
    funext x
    exact congrArg (fun z => f.base z) (Subsingleton.elim (α := Fin 1) _ x)
  right_inv _ := rfl

theorem comparable {d : SimplexCategory} (i j : Value (chain.obj d)) : i ≤ j ∨ j ≤ i := by
  have linear : ∀ f g : Fin (d.len + 1) →o Fin 2, f ≤ g ∨ g ≤ f := by
    intro f g
    by_cases p : ∀ x, f x ≤ g x
    · exact Or.inl p
    obtain ⟨x,hx⟩ := not_forall.mp p
    right
    intro y
    change g y ≤ f y
    rcases le_total y x with h | h
    · have := g.monotone h
      omega
    · have := f.monotone h
      omega
  have lift (a b : Value (chain.obj d)) (e : a.base ≤ b.base) : a ≤ b := by
    refine ⟨e,?_⟩
    rintro ⟨x,y⟩
    change (show Fin 2 × Fin 2 from a.pair (x,y)) ≤ b.pair (x,y)
    have c := le_total (α := Fin (d.len+1)) x y
    rw [a.agrees _ _ c,b.agrees _ _ c]
    exact ⟨e x,e y⟩
  exact (linear i.base j.base).imp (lift i j) (lift j i)

end
end RSTT.IntervalSite
