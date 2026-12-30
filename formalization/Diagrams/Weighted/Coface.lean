import Weighted.Walls

/-!
# The missing face and its intersection with a horn

In the horizontal direction the boundary is obtained from a horn
by attaching its missing face. The same holds after taking the
external pushout product with any vertical boundary.
-/
namespace RSTT.Simplicial.Transfer.Weighted.Coface
open Double
variable {m k l : Nat} (j : Fin (m+2)) (n : Nat)

def skip : Arrow m (m+1) where
  fn i := ⟨if i.val < j.val then i.val else i.val+1, by split <;> omega⟩
  mono := by
    intro a b h
    apply Fin.le_def.mpr
    dsimp
    split <;> (try split) <;> omega

def drop : Arrow (m+1) m where
  fn i := ⟨if i.val < j.val then i.val else i.val-1, by split <;> omega⟩
  mono := by
    intro a b h
    apply Fin.le_def.mpr
    dsimp
    split <;> (try split) <;> omega

theorem avoids (a : Fin (m+1)) : skip j a ≠ j := by
  have : (skip j a).val ≠ j.val := by simp only [skip]; split <;> omega
  exact fun e => this (congrArg Fin.val e)

theorem left (a : Fin (m+1)) : drop j (skip j a) = a := by
  apply Fin.ext
  simp only [drop,skip]
  split <;> (try split) <;> omega

theorem right (a : Fin (m+2)) (h : a ≠ j) : skip j (drop j a) = a := by
  apply Fin.ext
  simp only [drop,skip]
  split <;> (try split) <;> omega

theorem cancel (a b : Arrow k m) (h : (skip j).comp a = (skip j).comp b) : a = b := by
  apply Arrow.ext
  intro x
  have t : skip j (a x) = skip j (b x) := congrArg (fun f : Arrow k (m+1) => f x) h
  exact (left j _).symm.trans ((congrArg (drop j).fn t).trans (left j _))

theorem intersection (a : Arrow k m) :
    (hornPart j).test ((skip j).comp a) ↔ misses a := by
  constructor
  · rintro ⟨i,h,f⟩
    refine ⟨drop j i,fun x e => f x ?_⟩
    exact (congrArg (skip j).fn e).trans (right j i h)
  · rintro ⟨i,h⟩
    refine ⟨skip j i,avoids j i,fun x e => h x ?_⟩
    exact (left j _).symm.trans ((congrArg (drop j).fn e).trans (left j _))

def hornWall : Hom (Side.obj (hornPart j) n) (wall (m+1) n) where
  app z := ⟨z.val,Or.imp (fun ⟨i,_,h⟩ => ⟨i,h⟩) id z.property⟩
  nat _ _ _ := rfl

def missing : Hom (rectangle m n) (wall (m+1) n) where
  app z := ⟨((skip j).comp z.1,z.2),.inl ⟨j,fun i => avoids j ((show Arrow _ m from z.1) i)⟩⟩
  nat _ _ _ := rfl

def common : Hom (wall m n) (Side.obj (hornPart j) n) where
  app z := ⟨((skip j).comp z.val.1,z.val.2),Or.imp (intersection j _).mpr id z.property⟩
  nat _ _ _ := rfl

instance decideHorn (a : Arrow k (m+1)) : Decidable ((hornPart j).test a) := by
  unfold hornPart
  change Decidable (∃ i, i ≠ j ∧ ∀ x, a x ≠ i)
  infer_instance

def cover : Cover (common j n) (boundaryMap m n) (hornWall j n) (missing j n) where
  agree := rfl
  left a b h := Subtype.ext (congrArg (fun z => z.val) h)
  right a b h := by
    have e := congrArg Subtype.val h
    exact Prod.ext (cancel j _ _ (congrArg (fun z => z.1) e)) (congrArg (fun z => z.2) e)
  meet a b h := by
    have e : a.val = ((skip j).comp b.1,b.2) := congrArg Subtype.val h
    have t := a.property
    rw [e] at t
    exact ⟨⟨b,Or.imp (intersection j _).mp id t⟩,Subtype.ext e.symm,rfl⟩
  split z := by
    letI := decideHorn j z.val.1
    letI := decideMisses z.val.2
    by_cases h : (hornPart j).test z.val.1 ∨ misses z.val.2
    · exact .inl ⟨⟨z.val,h⟩,rfl⟩
    · have absent : ∀ x, z.val.1 x ≠ j := by
        obtain ⟨i,p⟩ := z.property.resolve_right (fun t => h (.inr t))
        by_cases a : i = j
        · exact a ▸ p
        · exact False.elim (h (.inl ⟨i,a,p⟩))
      exact .inr ⟨((drop j).comp z.val.1,z.val.2),
        Subtype.ext (Prod.ext (Arrow.ext (fun x => right j _ (absent x))) rfl)⟩

/-- Two successive lifts, first the missing face, then the full rectangle. -/
theorem lift {X Y : Double} {p : Hom X Y} (h : RectangleTest p) :
    Lifts (Side.into (hornPart j) n) p := by
  intro f g e
  let t := post (skip j) (Arrow.id n)
  have c : p.comp (f.comp (common j n)) = (g.comp t).comp (boundaryMap m n) :=
    congrArg (fun w => Hom.comp w (common j n)) e
  obtain ⟨b,u,v⟩ := h m n _ _ c
  obtain ⟨y,a,d,_⟩ := (cover j n).universal u.symm
  have q : p.comp y = g.comp (boundaryMap (m+1) n) :=
    (cover j n).unique
      ((congrArg p.comp a).trans e)
      ((congrArg p.comp d).trans v)
  obtain ⟨z,w,r⟩ := h (m+1) n _ _ q
  exact ⟨z,(congrArg (fun b => Hom.comp b (hornWall j n)) w).trans a,r⟩

end RSTT.Simplicial.Transfer.Weighted.Coface
