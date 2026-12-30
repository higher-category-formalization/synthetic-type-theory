import FinGeometry.Fibers

/-! Transport by an explicit horizontal lift with arbitrary vertical parameters. -/
open CategoryTheory Limits Opposite
open LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
namespace RSTT.ClassifyingDiagram.FinGeometry
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

namespace Transport
open Grothendieck
variable {C : Type u} [SmallCategory C] (F : C ⥤ Cat.{u,u}) {c d : C} (f : c ⟶ d)
  {n k : ℕ}

/-- Extract the horizontal edge parameter and retain the vertical simplex. -/
def corner (n : ℕ) : Box.{u} 1 n ⥤ Fin 2 × Box.{u} 0 n where
  obj x := (x.1.down,⟨⟨0⟩,x.2⟩)
  map {a b} g := (homOfLE (leOfHom g.1 : a.1 ≤ b.1), (𝟙 _,g.2))

abbrev side (i : Fin 2) := SimplexCategory.const ⦋0⦌ ⦋1⦌ i

def grid (Y : Grid (F.obj c) 0 n) : Grid (Grothendieck F) 1 n :=
  corner n ⋙ CategoryTheory.Functor.uncurry.obj
    (ComposableArrows.mk₁ (CategoryTheory.Functor.whiskerLeft Y (ιNatTrans (F := F) f)))

theorem first (Y : Grid (F.obj c) 0 n) :
    horizontal.{u} (side 0) n ⋙ grid F f Y = Y ⋙ ι F c := by
  refine CategoryTheory.Functor.ext (fun x => ?_) ?_
  · rcases x with ⟨⟨x⟩,s⟩
    fin_cases x
    rfl
  · rintro ⟨⟨x⟩,r⟩ ⟨⟨y⟩,s⟩ g
    fin_cases x
    fin_cases y
    change 𝟙 _ ≫ (ι F c).map (Y.map _) = 𝟙 _ ≫ (ι F c).map (Y.map _) ≫ 𝟙 _
    rw [Category.comp_id]
    rfl

theorem last (Y : Grid (F.obj c) 0 n) :
    horizontal.{u} (side 1) n ⋙ grid F f Y = (Y ⋙ (F.map f).toFunctor) ⋙ ι F d := by
  refine CategoryTheory.Functor.ext (fun x => ?_) ?_
  · rcases x with ⟨⟨x⟩,s⟩
    fin_cases x
    rfl
  · rintro ⟨⟨x⟩,r⟩ ⟨⟨y⟩,s⟩ g
    fin_cases x
    fin_cases y
    change 𝟙 _ ≫ (ι F d).map ((F.map f).toFunctor.map (Y.map _)) =
      𝟙 _ ≫ (ι F d).map ((F.map f).toFunctor.map (Y.map _)) ≫ 𝟙 _
    rw [Category.comp_id]
    rfl

def base (f : c ⟶ d) (n : ℕ) : Grid C 1 n :=
  corner n ⋙ CategoryTheory.Prod.fst _ _ ⋙ ComposableArrows.mk₁ f

theorem projects (Y : Grid (F.obj c) 0 n) :
    grid F f Y ⋙ Grothendieck.forget F = base f n := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨⟨x⟩,r⟩
    fin_cases x <;> rfl
  · rintro ⟨⟨x⟩,r⟩ ⟨⟨y⟩,s⟩ g
    have h : x ≤ y := (leOfHom g.1 : (⟨x⟩ : Hor.{u} 1) ≤ ⟨y⟩)
    fin_cases x <;> fin_cases y
    · change 𝟙 c ≫ 𝟙 c = 𝟙 c ≫ 𝟙 c ≫ 𝟙 c
      simp
    · change f ≫ 𝟙 d = 𝟙 c ≫ f ≫ 𝟙 d
      simp
    · exact False.elim ((by decide : ¬(1 : Fin 2) ≤ 0) h)
    · change 𝟙 d ≫ 𝟙 d = 𝟙 d ≫ 𝟙 d ≫ 𝟙 d
      simp

/-- A horizontal edge over f for every simplex of the source fiber. -/
def cell (x : Cell (F.obj c) 0 n) : Cell (Grothendieck F) 1 n :=
  (cells _ 1 n).symm (grid F f (cells _ 0 n x))

theorem source (x : Cell (F.obj c) 0 n) :
    ((diagram (Grothendieck F)).map (side 0).op).app (op ⦋n⦌) (cell F f x) =
      (Fiber.incl F c).app (op ⦋n⦌) x := by
  apply (cells _ 0 n).injective
  rw [cells_h,cell,Equiv.apply_symm_apply,first,cells_map]

theorem target (x : Cell (F.obj c) 0 n) :
    ((diagram (Grothendieck F)).map (side 1).op).app (op ⦋n⦌) (cell F f x) =
      (Fiber.incl F d).app (op ⦋n⦌)
        (((onFunctor (F.map f).toFunctor).app (op ⦋0⦌)).app (op ⦋n⦌) x) := by
  apply (cells _ 0 n).injective
  rw [cells_h,cell,Equiv.apply_symm_apply,last,cells_map,cells_map]

theorem over (x : Cell (F.obj c) 0 n) :
    ((onFunctor (Grothendieck.forget F)).app (op ⦋1⦌)).app (op ⦋n⦌) (cell F f x) =
      (cells C 1 n).symm (base f n) := by
  apply (cells C 1 n).injective
  rw [cells_map,cell,Equiv.apply_symm_apply,Equiv.apply_symm_apply,projects]

theorem natural (x : Cell (F.obj c) 0 n) (θ : ⦋k⦌ ⟶ ⦋n⦌) :
    ((diagram (Grothendieck F)).obj (op ⦋1⦌)).map θ.op (cell F f x) =
      cell F f (((diagram (F.obj c)).obj (op ⦋0⦌)).map θ.op x) := by
  apply (cells _ 1 k).injective
  rw [cells_v,cell,cell,Equiv.apply_symm_apply,Equiv.apply_symm_apply,cells_v]
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨⟨x⟩,r⟩
    fin_cases x <;> rfl
  · rintro ⟨⟨x⟩,r⟩ ⟨⟨y⟩,s⟩ g
    have h : x ≤ y := (leOfHom g.1 : (⟨x⟩ : Hor.{u} 1) ≤ ⟨y⟩)
    fin_cases x <;> fin_cases y
    · simp
      rfl
    · simp
      rfl
    · exact False.elim ((by decide : ¬(1 : Fin 2) ≤ 0) h)
    · simp
      rfl
end Transport

namespace Groups
open Transport
variable {C : Type u} [SmallCategory C] (G : C ⥤ Grpd.{u,u}) {c d : C} (f : c ⟶ d)

abbrev large := G ⋙ Grpd.forgetToCat
abbrev total := Grothendieck (large G)

def run : Fiber.V (large G) c ⟶ (diagram (total G)).obj (op ⦋1⦌) where
  app n := ↾fun x => cell (large G) f x
  naturality := by
    intro n k θ
    exact ConcreteCategory.hom_ext _ _ fun x => (natural (large G) f x θ.unop).symm

/-- Canonical horizontal lift of f on the entire nerve of the source groupoid. -/
def transport : nerve (G.obj c) ⟶ (diagram (total G)).obj (op ⦋1⦌) :=
  (Higher.zeroIso (G.obj c)).inv ≫ run G f

abbrev enter (c : C) := (identify G c).inv ≫ Fiber.eval (large G) c

theorem enter_eq (c : C) :
    enter G c = (Higher.zeroIso (G.obj c)).inv ≫ Fiber.incl (large G) c := by
  change (_ ≫ (Fiber.objIso (large G) c).hom) ≫ _ = _
  rw [Category.assoc]
  exact congrArg _ (show (Fiber.objIso (large G) c).hom ≫ _ = _ from
    NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ (Fiber.projects _ _ _)))

theorem starts :
    transport G f ≫ (diagram (total G)).map (side 0).op = enter G c := by
  rw [transport,Category.assoc,enter_eq]
  exact congrArg _ (show run G f ≫ _ = _ from
    NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ (source _ _)))

theorem commutes :
    (Higher.zeroIso (G.obj c)).inv ≫ (onFunctor (((large G).map f).toFunctor)).app (op ⦋0⦌) =
      nerveMap (G.map f) ≫ (Higher.zeroIso (G.obj d)).inv := by
  rw [Iso.inv_comp_eq,← Category.assoc,Iso.eq_comp_inv]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg (fun Y => Higher.idx.{u} n.unop.len ⋙ Y)
    (cells_map (((large G).map f).toFunctor) x)

/-- The output of the lift agrees strictly with the given groupoid action. -/
theorem ends :
    transport G f ≫ (diagram (total G)).map (side 1).op = nerveMap (G.map f) ≫ enter G d := by
  rw [transport,Category.assoc,enter_eq,← Category.assoc (nerveMap (G.map f)),
    ← commutes G f,Category.assoc]
  exact congrArg _ (show run G f ≫ _ = _ from
    NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ (target _ _)))

/-- Every vertical simplex lies over the base edge with constant vertical parameter. -/
theorem over_edge (n : ℕ) (x : (nerve (G.obj c)) _⦋n⦌) :
    ((P G).app (op ⦋1⦌)).app (op ⦋n⦌) ((transport G f).app (op ⦋n⦌) x) =
      (cells C 1 n).symm (base f n) :=
  Transport.over (large G) f ((Higher.zeroIso (G.obj c)).inv.app (op ⦋n⦌) x)
end Groups

end
end RSTT.ClassifyingDiagram.FinGeometry
