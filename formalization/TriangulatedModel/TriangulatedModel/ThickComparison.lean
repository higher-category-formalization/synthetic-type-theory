import TriangulatedModel.ThickDetection

/-!
# Restriction of the actual comparison locus

The order on the represented interval uses the pair component too.
Restriction of its comparison locus is an isomorphism on every
simplex, including for arbitrary parameters and vertical degrees.
-/
open CategoryTheory Opposite TinyInterval.Derived
open scoped Simplicial
namespace RSTT.IntervalSite
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000


abbrev onChains : Spaces.{u} ⥤ Simplices.{u} :=
  (Functor.whiskeringLeft _ _ _).obj chain.op

abbrev fromChains : Simplices.{u} ⥤ Spaces.{u} := chain.op.ran

abbrev includeChains : onChains.{u} ⊣ fromChains :=
  chain.op.ranAdjunction SSet.{u}

theorem chains_quillen : HigherToposTheory.IsQuillenAdjunction includeChains.{u} :=
  change_quillen chain.op

instance (D : Simplices.{u}) : IsIso (includeChains.counit.app D) := by
  unfold includeChains
  infer_instance

variable {X Y : Spaces.{u}} (i j : X ⟶ interval)

abbrev read (i : X ⟶ interval) (P : Objectᵒᵖ) (d : SimplexCategoryᵒᵖ)
    (x : (X.obj P).obj d) : Value P.unop := ((i.app P).app d x).down

def comparableAt (P : Objectᵒᵖ) (d : SimplexCategoryᵒᵖ) (x : (X.obj P).obj d) :=
  read i P d x ≤ read j P d x ∨ read j P d x ≤ read i P d x

theorem vertical {P : Objectᵒᵖ} {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e)
    {x : (X.obj P).obj d} (h : comparableAt i j P d x) :
    comparableAt i j P e ((X.obj P).map f x) := by
  have t (k : X ⟶ interval) : read k P e ((X.obj P).map f x) = read k P d x :=
    congrArg ULift.down (ConcreteCategory.congr_hom ((k.app P).naturality f) x)
  rw [comparableAt,t,t]
  exact h

theorem horizontal {P Q : Objectᵒᵖ} {d : SimplexCategoryᵒᵖ} (f : P ⟶ Q)
    {x : (X.obj P).obj d} (h : comparableAt i j P d x) :
    comparableAt i j Q d ((X.map f).app d x) := by
  have t (k : X ⟶ interval) : read k Q d ((X.map f).app d x) = reindex f.unop (read k P d x) :=
    congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (k.naturality f) d) x)
  rw [comparableAt,t,t]
  have m : Monotone (reindex f.unop) := by
    intro a b v
    exact inf_eq_left.mp ((map_inf (reindex f.unop) a b).symm.trans
      (congrArg (reindex f.unop) (inf_eq_left.mpr v)))
  exact h.imp (fun v => m v) (fun v => m v)

def part : Spaces.{u} where
  obj P :=
    { obj := fun d => {x // comparableAt i j P d x}
      map := fun f => ↾fun x => ⟨_,vertical i j f x.2⟩
      map_id := by
        intro d
        ext x
        exact (ConcreteCategory.congr_hom ((X.obj P).map_id d) x.val)
      map_comp := by
        intro d e k f g
        ext x
        exact (ConcreteCategory.congr_hom ((X.obj P).map_comp f g) x.val) }
  map f :=
    { app := fun _ => ↾fun x => ⟨_,horizontal i j f x.2⟩
      naturality := by
        intro d e a
        ext x
        exact (ConcreteCategory.congr_hom ((X.map f).naturality a) x.val) }
  map_id := by
    intro P
    ext d x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id P) d) x.val)
  map_comp := by
    intro P Q R f g
    ext d x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp f g) d) x.val)

def incl : part i j ⟶ X where
  app P := { app := fun d => ↾fun x => x.val, naturality := by intros; rfl }
  naturality := by intros; rfl

instance : Mono (incl i j) := by
  constructor
  intro Z f g h
  ext P d x
  apply Subtype.ext
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h P) d) x)

def onSimplex (a : SimplexCategory) :
    (part i j).obj (op (chain.obj a)) ≅ X.obj (op (chain.obj a)) where
  hom := (incl i j).app _
  inv :=
    { app := fun d => ↾fun x => ⟨x,comparable (d := a) _ _⟩
      naturality := by intros; rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem comparison_iso : IsIso (onChains.map (incl i j)) := by
  have h : ∀ d, IsIso ((onChains.map (incl i j)).app d) :=
    fun d => (onSimplex i j d.unop).isIso_hom
  exact NatIso.isIso_of_isIso_app _

end
end RSTT.IntervalSite
