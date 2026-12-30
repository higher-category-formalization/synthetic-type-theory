import FinLifts.Operation
import FinGeometry.Lift

/-!
# Operation groupoids with nontrivial loops

Keep the operations from FinLifts and add an independent abelian group of
automorphisms in each output. The nerve records those labels in degree one.
-/

namespace RSTT.OperadGeometry.Higher

open CategoryTheory Opposite HigherToposTheory MonoidalCategory
open RSTT.FinLifts
open RSTT.ClassifyingDiagram RSTT.ClassifyingDiagram.FinGeometry RSTT.Simplicial.Transfer.FinStar
open scoped _root_.Simplicial
noncomputable section
set_option backward.isDefEq.respectTransparency false

@[ext]
structure Track (O G : Type) where
  val : O

namespace Track

variable {O G P H : Type} [AddCommGroup G] [AddCommGroup H]

@[ext]
structure Cell (x y : Track O G) where
  label : G
  same : x.val = y.val

instance : Groupoid (Track O G) where
  Hom := Cell
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.label + g.label, f.same.trans g.same⟩
  inv f := ⟨-f.label, f.same.symm⟩
  id_comp _ := Cell.ext (zero_add _)
  comp_id _ := Cell.ext (add_zero _)
  assoc _ _ _ := Cell.ext (add_assoc _ _ _)
  inv_comp _ := Cell.ext (neg_add_cancel _)
  comp_inv _ := Cell.ext (add_neg_cancel _)

theorem eq_label {x y : Track O G} (h : x = y) : (eqToHom h).label = 0 := by
  subst y
  rfl

theorem comp_label {x y z : Track O G} (a : x ⟶ y) (b : y ⟶ z) :
    (a ≫ b).label = a.label + b.label := rfl

theorem ext_chain {n : ℕ} {x y : ComposableArrows (Track O G) n}
    (ho : ∀ i, (x.obj i).val = (y.obj i).val)
    (hm : ∀ {i j} (f : i ⟶ j), (x.map f).label = (y.map f).label) : x = y := by
  refine CategoryTheory.Functor.ext (fun i => Track.ext (ho i)) ?_
  intro i j f
  apply Cell.ext
  rw [comp_label, comp_label, eq_label, eq_label, zero_add, add_zero, hm]

def along (f : O → P) (g : G →+ H) : Track O G ⥤ Track P H where
  obj x := ⟨f x.val⟩
  map u := ⟨g u.label, congrArg f u.same⟩
  map_id _ := Cell.ext (map_zero g)
  map_comp _ _ := Cell.ext (map_add g _ _)

theorem loop (x : O) (g : G) (hg : g ≠ 0) :
    ClassifyingDiagram.Higher.hasLoop (nerve (Track O G)) := by
  let y : Track O G := ⟨x⟩
  let u : y ⟶ y := ⟨g, rfl⟩
  exact ClassifyingDiagram.Higher.detects _ (𝟙 _) (𝟙 _) (Category.id_comp _)
    (g := u) (h := 𝟙 y) (fun h => hg (congrArg Cell.label h))

end Track

variable {q : Prop} {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {W X Y Z : ListObj q A} {n : ℕ}

abbrev Hom (B : Type) (X Y : ListObj q A) := Track (X ⟶ Y) (Labels B Y.arity)
abbrev space (B : Type) [AddCommGroup B] (X Y : ListObj q A) := nerve (Hom B X Y)

theorem kan (B : Type) [AddCommGroup B] (X Y : ListObj q A) :
    (space B X Y).KanComplex := ClassifyingDiagram.Higher.kan _

def constant (B : Type) [AddCommGroup B] (u : X ⟶ Y) (n : ℕ) :
    ComposableArrows (Hom B X Y) n :=
  (CategoryTheory.Functor.const _).obj ⟨u⟩

/-- Horizontal composition of strings of automorphisms of operations. -/
def pair (u : ComposableArrows (Hom B X Y) n) (v : ComposableArrows (Hom B Y Z) n) :
    ComposableArrows (Hom B X Z) n where
  obj i := ⟨(u.obj i).val ≫ (v.obj i).val⟩
  map {i j} f := ⟨push (v.obj i).val.base (u.map f).label + (v.map f).label,
    by rw [(u.map f).same, (v.map f).same]⟩
  map_id i := by
    apply Track.Cell.ext
    change push _ (u.map (𝟙 i)).label + (v.map (𝟙 i)).label = 0
    rw [u.map_id, v.map_id]
    exact (congrArg (· + 0) (push_zero _)).trans (zero_add _)
  map_comp {i j k} f g := by
    apply Track.Cell.ext
    change push (v.obj i).val.base (u.map (f ≫ g)).label + (v.map (f ≫ g)).label =
      (push (v.obj i).val.base (u.map f).label + (v.map f).label) +
        (push (v.obj j).val.base (u.map g).label + (v.map g).label)
    rw [u.map_comp, v.map_comp, Track.comp_label, Track.comp_label, push_add, (v.map f).same]
    exact add_add_add_comm _ _ _ _

theorem pair_id (u : ComposableArrows (Hom B X Y) n) :
    pair u (constant B (𝟙 Y) n) = u := by
  refine Track.ext_chain (fun i => Category.comp_id _) ?_
  intro i j f
  exact (congrArg (· + 0) (push_id (u.map f).label)).trans (add_zero _)

theorem id_pair (u : ComposableArrows (Hom B X Y) n) :
    pair (constant B (𝟙 X) n) u = u := by
  refine Track.ext_chain (fun i => Category.id_comp _) ?_
  intro i j f
  exact (congrArg (· + (u.map f).label) (push_zero (u.obj i).val.base)).trans (zero_add _)

theorem pair_assoc (u : ComposableArrows (Hom B W X) n)
    (v : ComposableArrows (Hom B X Y) n) (w : ComposableArrows (Hom B Y Z) n) :
    pair (pair u v) w = pair u (pair v w) := by
  refine Track.ext_chain (fun i => Category.assoc _ _ _) ?_
  intro i j f
  change push (w.obj i).val.base (push (v.obj i).val.base (u.map f).label + (v.map f).label) +
    (w.map f).label =
      push ((v.obj i).val.base.seq (w.obj i).val.base) (u.map f).label +
        (push (w.obj i).val.base (v.map f).label + (w.map f).label)
  rw [push_add, push_seq, add_assoc]

end
end RSTT.OperadGeometry.Higher
