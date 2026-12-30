import GroupoidAxes.Loops

/-!
# The diagonal of the classifying diagram of a small group is Kan

A grid with values in the one-object groupoid is determined by its
diagonal chain and, for each ordered pair (i,j), the vertical arrow from
(i,i) to (i,j). The latter labels are free off the diagonal. A pair of
labels on each edge determines all such data on arbitrary test objects.
-/

open CategoryTheory Limits Opposite MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
open RSTT.ClassifyingDiagram RSTT.ClassifyingDiagram.Higher RSTT.YonedaBridge
open scoped Simplicial SSet.modelCategoryQuillen

namespace RSTT.RezkComparison.GroupoidAxes.Decoration
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 550000

variable {G : Type} [Group G] {n m : ℕ}

abbrev N (G : Type) [Group G] := nerve (SingleObj G)
abbrev Z (G : Type) [Group G] := Axes.diag (diagram (SingleObj G))
abbrev I (n : ℕ) := Fin (n+1)
abbrev square (i j : I n) : Box.{0} n n := (⟨i⟩,⟨⟨j⟩⟩)

def index (n : ℕ) : I n ⥤ Box.{0} n n where
  obj i := square i i
  map f := (homOfLE (leOfHom f),())

abbrev grid (G : Type) [Group G] (n : ℕ) := Grid (SingleObj G) n n
abbrev cat (G : Type) [Group G] (n : ℕ) := I n ⥤ SingleObj G

def label (F : grid G n) (i j : I n) : G :=
  F.map (X := square i i) (Y := square i j) (𝟙 _,())

@[simp] theorem label_diag (F : grid G n) (i : I n) : label F i i = 1 :=
  F.map_id (square i i)

def chain (F : grid G n) : cat G n := index n ⋙ F

private theorem one {a b : SingleObj G} (e : a = b) : (eqToHom e : G) = 1 := by
  subst b
  rfl

private theorem gridExt {C : Type} [SmallCategory C] {F H : C ⥤ SingleObj G}
    (w : ∀ (p q : C) (a : p ⟶ q), (F.map a : G) = H.map a) : F = H := by
  refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) ?_
  intro p q a
  rw [SingleObj.comp_as_mul,SingleObj.comp_as_mul,one,mul_one,one_mul]
  exact w p q a

def assemble (c : cat G n) (l : I n → I n → G) : grid G n where
  obj p := c.obj p.1.down
  map {p q} a := l q.1.down q.2.as.down *
    (c.map (homOfLE (leOfHom a.1 : p.1.down ≤ q.1.down)) : G) * (l p.1.down p.2.as.down)⁻¹
  map_id p := by
    change l p.1.down p.2.as.down * (c.map (𝟙 p.1.down) : G) * (l p.1.down p.2.as.down)⁻¹ = 1
    rw [CategoryTheory.Functor.map_id,SingleObj.id_as_one,mul_one,mul_inv_cancel]
  map_comp {p q r} a b := by
    let i : p.1.down ⟶ q.1.down := homOfLE (leOfHom a.1 : p.1.down ≤ q.1.down)
    let j : q.1.down ⟶ r.1.down := homOfLE (leOfHom b.1 : q.1.down ≤ r.1.down)
    let x := l p.1.down p.2.as.down
    let y := l q.1.down q.2.as.down
    let z := l r.1.down r.2.as.down
    change z * c.map (i ≫ j) * x⁻¹ = z * c.map j * y⁻¹ * (y * c.map i * x⁻¹)
    rw [CategoryTheory.Functor.map_comp,SingleObj.comp_as_mul]
    simp only [mul_assoc,inv_mul_cancel_left]

theorem chain_assemble (c : cat G n) (l : I n → I n → G) (h : ∀ i, l i i = 1) :
    chain (assemble c l) = c := by
  apply gridExt
  intro p q a
  change l q q * c.map a * (l p p)⁻¹ = c.map a
  rw [h,h,one_mul,inv_one,mul_one]

theorem assemble_chain (F : grid G n) : assemble (chain F) (label F) = F := by
  apply gridExt
  intro p q a
  let i : p.1.down ⟶ q.1.down := homOfLE (leOfHom a.1 : p.1.down ≤ q.1.down)
  let s : (index n).obj p.1.down ⟶ p := (𝟙 _,())
  let t : (index n).obj q.1.down ⟶ q := (𝟙 _,())
  have e : (index n).map i ≫ t = s ≫ a :=
    Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have h := congrArg F.map e
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
    SingleObj.comp_as_mul,SingleObj.comp_as_mul] at h
  change F.map t * F.map ((index n).map i) * (F.map s : G)⁻¹ = F.map a
  rw [h,mul_inv_cancel_right]

def gridOf (z : (Z G) _⦋n⦌) : grid G n := cells (SingleObj G) n n z

theorem gridOf_map (z : (Z G) _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    gridOf ((Z G).map θ.op z) =
      ClassifyingDiagram.vertical m θ ⋙ ClassifyingDiagram.horizontal θ n ⋙ gridOf z := by
  let W := diagram (SingleObj G)
  change cells (SingleObj G) m m
    ((W.obj (op ⦋m⦌)).map θ.op ((W.map θ.op).app (op ⦋n⦌) z)) = _
  rw [cells_v,cells_h]
  rfl

def diagonal (G : Type) [Group G] : Z G ⟶ N G where
  app _ := ↾fun z => chain (gridOf z)
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro z
    change chain (gridOf ((Z G).map θ z)) = _
    erw [gridOf_map z θ.unop]
    rfl

/-- In the grid presentation this is the general coherent-nerve projection. -/
theorem computes (G : Type) [Group G] : Coherent.project (N G) = diagonal G := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (nerve_cells (C := SingleObj G) (m := d.unop.len) (n := d.unop.len) z) d)
    (index d.unop.len)).symm

variable {A B : SSet.{0}}

def code (z : (Z G) _⦋1⦌) : G × G := (label (gridOf z) 0 1,label (gridOf z) 1 0)

def decorate (l : A _⦋1⦌ → G × G) (x : A _⦋n⦌) (i j : I n) : G :=
  if h : i ≤ j then
    (l (A.map (SimplexCategory.mkOfLe i j h).op x)).1 *
      (l (A.map (SimplexCategory.mkOfLe i i le_rfl).op x)).1⁻¹
  else
    (l (A.map (SimplexCategory.mkOfLe j i (le_of_not_ge h)).op x)).2 *
      (l (A.map (SimplexCategory.mkOfLe i i le_rfl).op x)).2⁻¹

@[simp] theorem at_diag (l : A _⦋1⦌ → G × G) (x : A _⦋n⦌) (i : I n) :
    decorate l x i i = 1 := by simp [decorate]

private theorem edge (x : A _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (i j : I m) (h : i ≤ j) :
    A.map (SimplexCategory.mkOfLe i j h).op (A.map θ.op x) =
      A.map (SimplexCategory.mkOfLe _ _ (θ.toOrderHom.monotone h)).op x := by
  rw [← CategoryTheory.Functor.map_comp_apply,← op_comp,
    show SimplexCategory.mkOfLe i j h ≫ θ =
      SimplexCategory.mkOfLe _ _ (θ.toOrderHom.monotone h) from SimplexCategory.Hom.ext_one_left _ _]

theorem at_map (l : A _⦋1⦌ → G × G) (x : A _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (i j : I m) :
    decorate l (A.map θ.op x) i j = decorate l x (θ.toOrderHom i) (θ.toOrderHom j) := by
  by_cases h : i ≤ j
  · simp only [decorate,dite_eq_left h,dite_eq_left (θ.toOrderHom.monotone h),edge]
  · have r := θ.toOrderHom.monotone (le_of_not_ge h)
    by_cases t : θ.toOrderHom i ≤ θ.toOrderHom j
    · have e := le_antisymm r t
      rw [e,at_diag]
      simp only [decorate,dite_eq_right h,edge,e,mul_inv_cancel]
    · simp only [decorate,dite_eq_right h,dite_eq_right t,edge]

def extend (f : A ⟶ N G) (l : A _⦋1⦌ → G × G) : A ⟶ Z G where
  app d := ↾fun x => (cells (SingleObj G) d.unop.len d.unop.len).symm
    (assemble (f.app d x) (decorate l x))
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply (cells (SingleObj G) e.unop.len e.unop.len).injective
    change cells (SingleObj G) _ _ ((cells _ _ _).symm _) = gridOf ((Z G).map θ _)
    erw [Equiv.apply_symm_apply,gridOf_map _ θ.unop]
    unfold gridOf
    erw [Equiv.apply_symm_apply,NatTrans.naturality_apply f θ x]
    apply gridExt
    intro p q a
    change decorate l (A.map θ x) q.1.down q.2.as.down * _ *
      (decorate l (A.map θ x) p.1.down p.2.as.down)⁻¹ = _
    erw [at_map _ _ θ.unop,at_map _ _ θ.unop]
    rfl

theorem extend_projection (f : A ⟶ N G) (l : A _⦋1⦌ → G × G) :
    extend f l ≫ diagonal G = f := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  change chain (cells _ _ _ ((cells _ _ _).symm _)) = _
  rw [Equiv.apply_symm_apply,chain_assemble _ _ (at_diag _ _)]

theorem at_code (f : A ⟶ Z G) (l : A _⦋1⦌ → G × G)
    (h : ∀ x, l x = code (f.app (op ⦋1⦌) x)) (x : A _⦋n⦌) (i j : I n) :
    decorate l x i j = label (gridOf (f.app (op ⦋n⦌) x)) i j := by
  unfold decorate
  split
  · simp only [h,NatTrans.naturality_apply,code,gridOf_map]
    change label (gridOf (f.app (op ⦋n⦌) x)) i j *
      (label (gridOf (f.app (op ⦋n⦌) x)) i i)⁻¹ = _
    rw [label_diag,inv_one,mul_one]
  · simp only [h,NatTrans.naturality_apply,code,gridOf_map]
    change label (gridOf (f.app (op ⦋n⦌) x)) i j *
      (label (gridOf (f.app (op ⦋n⦌) x)) i i)⁻¹ = _
    rw [label_diag,inv_one,mul_one]

theorem trivial : (monomorphisms SSet).rlp (diagonal G) := by
  intro A B i hi
  constructor
  intro a b sq
  let l := Function.extend (i.app (op ⦋1⦌)) (fun x => code (a.app (op ⦋1⦌) x)) (fun _ => (1,1))
  refine CommSq.HasLift.mk' ⟨extend b l,?_,extend_projection _ _⟩
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply (cells (SingleObj G) d.unop.len d.unop.len).injective
  change cells _ _ _ ((cells _ _ _).symm (assemble (b.app d (i.app d x)) _)) = _
  rw [Equiv.apply_symm_apply]
  have hc : b.app d (i.app d x) = chain (gridOf (a.app d x)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w d) x).symm
  have hm : Mono i := hi
  have hl : ∀ y, l (i.app (op ⦋1⦌) y) = code (a.app (op ⦋1⦌) y) :=
    Function.Injective.extend_apply ((CategoryTheory.mono_iff_injective (i.app (op ⦋1⦌))).mp inferInstance) _ _
  have e : decorate l (i.app d x) = label (gridOf (a.app d x)) := by
    funext r s
    rw [← at_code a (fun y => l (i.app (op ⦋1⦌) y)) hl x r s]
    simp only [decorate,NatTrans.naturality_apply]
  erw [hc,e,assemble_chain]
  rfl

theorem kanDiagonal (G : Type) [Group G] : (Z G).KanComplex := by
  let : (N G).KanComplex := kan (SingleObj G)
  let : HomotopicalAlgebra.Fibration (diagonal G) :=
    (SSet.modelCategoryQuillen.fibration_iff _).mpr
      (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ trivial)
  exact HomotopicalAlgebra.isFibrant_of_fibration (diagonal G)

theorem permutation_diagonal : (Axes.diag Example.W).KanComplex ∧ hasLoop (Axes.diag Example.W) :=
  ⟨kanDiagonal Perm,permutation (Coherent.embed _) (Coherent.project _) (Coherent.retract _)⟩

end
end RSTT.RezkComparison.GroupoidAxes.Decoration
