import TriangulatedModel.TriangleRealization

/-!
# Three faces of the dependent triangle

The triples use the actual interval witnesses at the bottom, top and
diagonal. Under the sum comparison they induce the three standard
monotone maps from the two-element chain to the three-element chain.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace A2
variable {X Y : Cubes.{u}}

abbrev triples (X : Cubes.{u}) := (triangleCondition X).total
abbrev dropProof (X : Cubes.{u}) : triples X ⟶ second X := (triangleCondition X).projection

theorem proof_mono (X : Cubes.{u}) : Mono (dropProof X) := by
  have : Mono (triangleCondition X).d.p := id_mono
  change Mono (pullback.fst _ _)
  infer_instance

def tuple (f : Y ⟶ X) (i j : Y ⟶ interval) (e : meet j i = j) : Y ⟶ triples X :=
  (triangleCondition X).pair (point f i j) (by
    unfold triangleCondition
    rw [← le_pull,point_left,point_right]
    exact proof _ _ e)

@[reassoc] theorem tuple_drop (f : Y ⟶ X) (i j : Y ⟶ interval) (e : meet j i = j) :
    tuple f i j e ≫ dropProof X = point f i j := Family.pair_projection _ _ _

def tripleRank (X : Cubes.{u}) : triples X ⟶ twoSimplex := (unpack X).inv ≫ simplex X

theorem tuple_rank (f : Y ⟶ X) (i j : Y ⟶ interval) (e : meet j i = j) :
    tuple f i j e ≫ tripleRank X = rank i j := by
  have h : (unpack X).inv ≫ forget X = dropProof X := Iso.inv_hom_id_assoc _ _
  rw [tripleRank,simplex,rank_pull,rank_pull,← top_forget,← bottom_forget,← Category.assoc
    (unpack X).inv,← Category.assoc (unpack X).inv,h,← Category.assoc,tuple_drop,point_left,
    ← Category.assoc,tuple_drop,point_right]

variable (X : Cubes.{u})
def side : first X ⟶ triples X :=
  tuple (I X).projection (topVar X) (lo _) (botLe _)

def other : first X ⟶ triples X :=
  tuple (I X).projection (hi _) (topVar X) (leTop _)

def diag : first X ⟶ triples X :=
  tuple (I X).projection (topVar X) (topVar X) (leSelf _)

def face01 : Fin 2 →o Fin 3 := ⟨fun x => count x 0,by
  intro i j h
  exact Nat.add_le_add_right h 0⟩
def face12 : Fin 2 →o Fin 3 := ⟨fun x => count 1 x,by
  intro i j h
  exact Nat.add_le_add_left h 1⟩
def face02 : Fin 2 →o Fin 3 := ⟨fun x => count x x,by
  intro i j h
  exact Nat.add_le_add h h⟩

theorem side_rank : side X ≫ tripleRank X = topVar X ≫ Simplicial.post face01 := by
  rw [side,tuple_rank]
  rfl

theorem other_rank : other X ≫ tripleRank X = topVar X ≫ Simplicial.post face12 := by
  rw [other,tuple_rank]
  rfl

theorem diag_rank : diag X ≫ tripleRank X = topVar X ≫ Simplicial.post face02 := by
  rw [diag,tuple_rank]
  rfl

def anchor : triples X ⟶ first X := dropProof X ≫ (I (first X)).projection

@[reassoc] theorem side_anchor : side X ≫ anchor X = 𝟙 _ := by
  rw [anchor,← Category.assoc,side,tuple_drop,point,Family.pair_projection]
  apply (I X).square.hom_ext
  · rw [Family.pair_coord,Category.id_comp]
  · rw [Family.pair_projection,Category.id_comp]

@[reassoc] theorem diag_anchor : diag X ≫ anchor X = 𝟙 _ := by
  rw [anchor,← Category.assoc,diag,tuple_drop,point,Family.pair_projection]
  apply (I X).square.hom_ext
  · rw [Family.pair_coord,Category.id_comp]
  · rw [Family.pair_projection,Category.id_comp]

abbrev zero : X ⟶ first X := (I X).graph (value (lo X))

theorem common : zero X ≫ side X = zero X ≫ diag X := by
  have := proof_mono X
  apply (cancel_mono (dropProof X)).mp
  rw [Category.assoc,Category.assoc,side,diag,tuple_drop,tuple_drop]
  apply square_ext
  · rw [Category.assoc,Category.assoc,point_base,point_base]
  · rw [Category.assoc,Category.assoc,point_left,point_left]
  · rw [Category.assoc,Category.assoc,point_right,point_right,topVar,zero,Family.graph_coord]
    rfl

end A2
end RSTT.Triangulated.Context
