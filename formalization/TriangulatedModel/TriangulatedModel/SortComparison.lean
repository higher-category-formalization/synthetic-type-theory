import TriangulatedModel.SortTerm
import TriangulatedModel.RawSorting

/-!
# Sorting in the source theory and the split model

For arbitrary open interval arguments, both projections of the source
term convert to expressions whose interpretations are calculated by
ordinary application. These coordinates uniquely specify a section of
the actual double sum.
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
open FlatParameters
open TT (Expr)
variable {g : Env} {X : Cubes.{u+1}} {G : Scope.Frame g X}
    {x y : Expr} {i j : X ⟶ interval}

def output (i j : X ⟶ interval) : X ⟶ (triangle X).total :=
  point (𝟙 X) i j ≫ interpreted X

theorem output_base (i j : X ⟶ interval) :
    output i j ≫ (triangle X).projection = 𝟙 X := by
  rw [output,Category.assoc,interpreted_sort,sort_base,point_base]

theorem output_top (i j : X ⟶ interval) :
    output i j ≫ topMap X = join i j := by
  rw [output,Category.assoc,higher,join_pull,point_left,point_right]

theorem output_bottom (i j : X ⟶ interval) :
    output i j ≫ bottomMap X = meet i j := by
  rw [output,Category.assoc,lower,meet_pull,point_left,point_right]

def Reads (G : Scope.Frame g X) (x y : Expr) (i j : X ⟶ interval)
    (t : X ⟶ (triangle X).total) : Prop :=
  Judges g (evaluate Triangle.ordering x y) Triangle.shape ∧
  t ≫ (triangle X).projection = 𝟙 X ∧
  Conv (Triangle.first (evaluate Triangle.ordering x y)) (evaluate (.basic .join) x y) ∧
  Conv (Triangle.second (evaluate Triangle.ordering x y)) (evaluate (.basic .meet) x y) ∧
  Russell.Elab (.tm G (evaluate (.basic .join) x y) Triangle.I (I X) (value (t ≫ topMap X))) ∧
  Russell.Elab (.tm G (evaluate (.basic .meet) x y) Triangle.I (I X) (value (t ≫ bottomMap X))) ∧
  t ≫ topMap X = A2.apply (X := X) (meaning X .join trivial).term i j ∧
  t ≫ bottomMap X = A2.apply (X := X) (meaning X .meet trivial).term i j

theorem reads (a : Russell.Elab (.tm G x Triangle.I (I X) (value i)))
    (b : Russell.Elab (.tm G y Triangle.I (I X) (value j))) :
    Reads G x y i j (output i j) := by
  obtain ⟨l,r⟩ := Raw.comparison x y
  have ax : Judges g x Triangle.I := a.forget
  have by' : Judges g y Triangle.I := b.forget
  unfold Reads
  rw [output_base,output_top,output_bottom,join_read,meet_read]
  exact ⟨((Triangle.orderingTyped g).applyFn ax).applyFn by',rfl,l,r,a.join b,a.meet b,rfl,rfl⟩

theorem reads_unique (a : Russell.Elab (.tm G x Triangle.I (I X) (value i)))
    (b : Russell.Elab (.tm G y Triangle.I (I X) (value j))) :
    ∃! t, Reads G x y i j t := by
  refine ⟨output i j, reads a b, ?_⟩
  rintro t ⟨_,p,_,_,_,_,l,r⟩
  apply (cancel_mono (forget X)).mp
  apply square_ext
  · rw [Category.assoc,Category.assoc,forget_base,p,output_base]
  · rw [Category.assoc,Category.assoc,top_forget,l,output_top,join_read]
  · rw [Category.assoc,Category.assoc,bottom_forget,r,output_bottom,meet_read]

theorem returns (t : X ⟶ (triangle X).total) (h : t ≫ (triangle X).projection = 𝟙 X) :
    output (t ≫ topMap X) (t ≫ bottomMap X) = t := by
  have e : point (𝟙 X) (t ≫ topMap X) (t ≫ bottomMap X) = t ≫ forget X := by
    apply square_ext
    · rw [point_base,Category.assoc,forget_base,h]
    · rw [point_left,Category.assoc,top_forget]
    · rw [point_right,Category.assoc,bottom_forget]
  rw [output,e,Category.assoc,retract,Category.comp_id]

theorem comparison (G : Scope.Frame g X) :
    Russell.Elab (.ty G Triangle.shape (triangle X) (bounded X)) ∧
    Judges g Triangle.retraction
      (.bind .pi Triangle.shape (.two .ident (.var 0) (Triangle.sortAt (.var 0)))) ∧
    (triangle X).body (motive X) (retraction X) = sortPath X ∧
    forget X ≫ interpreted X = 𝟙 _ ∧
    ∀ t : (triangle X).Value,
      output ((triangle X).graph t ≫ topMap X) ((triangle X).graph t ≫ bottomMap X) =
        (triangle X).graph t :=
  ⟨Russell.Elab.simplex G,Triangle.retractionTyped g,retraction_beta X,retract X,
    fun t => returns _ ((triangle X).graph_projection t)⟩

end A2
end RSTT.Triangulated.Context
